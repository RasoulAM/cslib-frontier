/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.Pairing.SXDH
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Crypto.Game.Repeat
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Sub-exponential circuit Multi-DDH and `k = 1` Matrix-DDH (`SubExpMDDH`)

Proves circuit-level random self-reductions from `SubExpDDH` and `SubExpSXDH` to:

1. **Single-secret Multi-DDH (`SubExpSingleSecretMultiDDH`, equivalently `Q`-fold `D₁`-MDDH /
   `2 × Q` rank-1 Matrix-DDH)**: tight single-call random self-reduction reusing
   `PrimeOrderGroupFamily.ddhFixedURerandomizeComp` and `advantage_singleSecretMultiDDHGame_le`
   ([BonehShoup2023], Exercises 10.8 and 10.11, pp. 425-426), incurring additive polynomial circuit
   overhead and loss `1 * ε_DDH + E[1 / q] + 4 * count / 2 ^ κ` (no factor of `count` multiplying
   `ε_DDH`), for any polynomially bounded `count`.
2. **Two-parameter `(n, m)` Multi-DDH (I) (`SubExpMultiDDH`)**: tight single-call random
   self-reduction reusing `PrimeOrderGroupFamily.ddhShiftAndRerandomizeComp` and
   `advantage_multiDDHGame_le`, incurring additive polynomial circuit overhead and loss
   `1 * ε_DDH + E[1 / q] + 2 * n * (1 + 2 * m) / 2 ^ κ`, for any polynomially bounded `n` and `m`.
3. **General `(rows, cols)` `k = 1` Matrix-DDH (`SubExpMDDH`)**: distinguishing
   `(A • g, (A ⊗ S) • g)` from `(A • g, U • g)` for `A ∈ (ZMod q)^rows` and `S ∈ (ZMod q)^cols`,
   reduced via a `cols`-step hybrid (`CircuitIndistinguishableAt.hybrid`) from tight
   `SubExpSingleSecretMultiDDH` (hence tight at `cols = 1` and polynomial loss `cols` in general),
   with explicit polynomial circuit-size accounting in both `G₀` and `G₁` from `SubExpSXDH` for any
   polynomially bounded `rows` and `cols`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.singleSecretMultiDDHRealWordEnsemble`,
  `Cslib.Crypto.PrimeOrderGroupFamily.singleSecretMultiDDHRandomWordEnsemble`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpSingleSecretMultiDDH`: encoded word ensembles and
  sub-exponential circuit security for single-secret Multi-DDH (`2 × Q` / `Q`-fold `D₁`-MDDH).
* `Cslib.Crypto.PrimeOrderGroupFamily.multiDDHRealWordEnsemble`,
  `Cslib.Crypto.PrimeOrderGroupFamily.multiDDHRandomWordEnsemble`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpMultiDDH`: encoded word ensembles and sub-exponential
  circuit security for two-parameter `(n, m)` Multi-DDH (I).
* `Cslib.Crypto.PrimeOrderGroupFamily.MDDHInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMDDHInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.mddhRealWordEnsemble`,
  `Cslib.Crypto.PrimeOrderGroupFamily.mddhRandomWordEnsemble`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpMDDH`: input layout, word ensembles, and
  sub-exponential circuit security for `(rows, cols)` `k = 1` Matrix-DDH.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.circuitIndistinguishableAt_singleSecretMultiDDH_of_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH.subExpSingleSecretMultiDDH`: tight concrete and
  sub-exponential reductions for single-secret Multi-DDH (`D₁`-MDDH).
* `Cslib.Crypto.PrimeOrderGroupFamily.circuitIndistinguishableAt_multiDDH_of_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH.subExpMultiDDH`: tight concrete and
  sub-exponential reductions for two-parameter Multi-DDH (I).
* `Cslib.Crypto.PrimeOrderGroupFamily.circuitIndistinguishableAt_mddh_of_singleSecretMultiDDH`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH.subExpMDDH`: hybrid reduction from single-secret
  Multi-DDH / `SubExpDDH` to `(rows, cols)` `k = 1` Matrix-DDH.
* `Cslib.Crypto.PairingGroupFamily.SubExpSXDH.subExpSingleSecretMultiDDH_left`,
  `Cslib.Crypto.PairingGroupFamily.SubExpSXDH.subExpSingleSecretMultiDDH_right`,
  `Cslib.Crypto.PairingGroupFamily.SubExpSXDH.subExpMultiDDH_left`,
  `Cslib.Crypto.PairingGroupFamily.SubExpSXDH.subExpMultiDDH_right`,
  `Cslib.Crypto.PairingGroupFamily.SubExpSXDH.subExpMDDH_left`,
  `Cslib.Crypto.PairingGroupFamily.SubExpSXDH.subExpMDDH_right`,
  `Cslib.Crypto.SubExpSXDH.subExpSingleSecretMultiDDH_left`,
  `Cslib.Crypto.SubExpSXDH.subExpSingleSecretMultiDDH_right`,
  `Cslib.Crypto.SubExpSXDH.subExpMultiDDH_left`,
  `Cslib.Crypto.SubExpSXDH.subExpMultiDDH_right`,
  `Cslib.Crypto.SubExpSXDH.subExpMDDH_left`,
  `Cslib.Crypto.SubExpSXDH.subExpMDDH_right`: `G₀` and `G₁` specializations from `SubExpSXDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11, Exercises 10.8, 10.9, and 10.11 (pp. 425-426).
* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], §1.1 (p. 2), Definition 2.1 (p. 5), and Theorem 5.5 (p. 22)
  (arXiv:2008.09317v1).
-/

public section

namespace Cslib.Crypto

open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Turing.MultiTapeTM Filter
open scoped ENNReal NNReal

/-! ### File-local prefix-append helper -/

private theorem circuitIndistinguishableAt_map_append {wX wTotal sizeBound : ℕ} {err : ℝ≥0}
    (pref : List Bool) {X Y : PMF (List Bool)} (hTotal : pref.length + wX ≤ wTotal)
    (h : CircuitIndistinguishableAt wX (sizeBound + 2) err X Y) :
    CircuitIndistinguishableAt wTotal sizeBound err (X.map (pref ++ ·)) (Y.map (pref ++ ·)) := by
  simpa only [PMF.pure_bind] using
    CircuitIndistinguishableAt.bind_map_append (wX := wX) (wTotal := wTotal)
      (sizeBound := sizeBound) (PMF.pure ()) (fun _ => pref) (fun _ => X) (fun _ => Y)
      (fun _ _ => hTotal) (fun _ _ => h)

/-! ### Prime-order group family Multi-DDH and `k = 1` MDDH -/

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

private theorem length_encDesc_le_of_ddhWidth {setup : ℕ → PMF F.Desc} {w : ℕ → ℕ} {κ : ℕ}
    (hX : ∀ bs ∈ (F.ddhRealWordEnsemble setup κ).support, bs.length ≤ w κ)
    {d : F.Desc} (hd : d ∈ (setup κ).support) :
    (F.encDesc d).length ≤ w κ := by
  have htup : (0, 0, 0) ∈ (F.ddhRealTupleLaw d).support := by
    simp only [ddhRealTupleLaw, supp_norm]
    exact ⟨0, 0, by simp⟩
  have hword : F.encDDHInput ⟨⟨κ, d, 0, 0⟩, 0⟩ ∈ (F.ddhRealWordEnsemble setup κ).support := by
    simp only [ddhRealWordEnsemble, supp_norm]
    exact ⟨d, hd, (0, 0, 0), htup, rfl⟩
  have hle := hX _ hword
  have hlen :
      (F.encDDHInput ⟨⟨κ, d, 0, 0⟩, 0⟩).length =
        2 * κ + 2 * (F.encDesc d).length + 2 * (F.encode d 0).length +
          2 * (F.encode d 0).length + (F.encode d 0).length + 4 := by
    rw [F.encDDHInput_apply]
    enc_len
  omega

private theorem encode_le_of_descLen {descLen : ℕ → ℕ} {κ : ℕ} {d : F.Desc}
    (hd : (F.encDesc d).length ≤ descLen κ) (g : F.Carrier d) :
    (F.encode d g).length ≤
      F.exists_length_encode_le.choose *
        (descLen κ + 1) ^ F.exists_length_encode_le.choose_spec.choose :=
  (F.exists_length_encode_le.choose_spec.choose_spec d g).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) _))

private theorem length_encList_encCarrierPair_le {d : F.Desc} {b : ℕ}
    (pairs : List (F.Carrier d × F.Carrier d)) (hb : ∀ g : F.Carrier d, (F.encode d g).length ≤ b) :
    (encList (F.encCarrierPair d) pairs).length ≤ pairs.length * (6 * b + 3) := by
  have h1 := length_encList_le (F.encCarrierPair d) pairs (b := 3 * b + 1) fun p _ => by
    rw [F.encCarrierPair_apply]
    have hp1 := hb p.1
    have hp2 := hb p.2
    have hl : (encProd encBits encBits (F.encode d p.1, F.encode d p.2)).length =
        2 * (F.encode d p.1).length + (F.encode d p.2).length + 1 := by enc_len
    omega
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

private noncomputable def ddhInputLaw (setup : ℕ → PMF F.Desc)
    (tupleLaw : (d : F.Desc) → PMF (F.Carrier d × F.Carrier d × F.Carrier d)) (κ : ℕ) :
    PMF F.DDHInput :=
  (setup κ).bind fun d => (tupleLaw d).map fun (u, v, w) => ⟨⟨κ, d, u, v⟩, w⟩

private theorem map_ddhInputLaw_real (setup : ℕ → PMF F.Desc) (κ : ℕ) :
    (F.ddhInputLaw setup F.ddhRealTupleLaw κ).map F.encDDHInput =
      F.ddhRealWordEnsemble setup κ := by
  simp [ddhInputLaw, ddhRealWordEnsemble, PMF.map_bind, PMF.map_comp, Function.comp_def]

private theorem map_ddhInputLaw_random (setup : ℕ → PMF F.Desc) (κ : ℕ) :
    (F.ddhInputLaw setup F.ddhRandomTupleLaw κ).map F.encDDHInput =
      F.ddhRandomWordEnsemble setup κ := by
  simp [ddhInputLaw, ddhRandomWordEnsemble, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-! #### 1. Single-secret Multi-DDH (`2 × Q` / `Q`-fold `D₁`-MDDH) - tight random self-reduction -/

/-- Real word ensemble for single-secret Multi-DDH (`2 × Q` / `Q`-fold `D₁`-MDDH) encoded via
`F.encSingleSecretMultiDDHInput`. -/
@[expose] noncomputable def singleSecretMultiDDHRealWordEnsemble (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  (setup κ).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (F.multiDDHRealTupleLaw d (Fin (count κ)) α).map fun tuple =>
        F.encSingleSecretMultiDDHInput ⟨κ, d, α • F.generator d, List.ofFn tuple⟩

/-- Random word ensemble for single-secret Multi-DDH (`2 × Q` / `Q`-fold `D₁`-MDDH) encoded via
`F.encSingleSecretMultiDDHInput`. -/
@[expose] noncomputable def singleSecretMultiDDHRandomWordEnsemble (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  (setup κ).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (F.multiDDHRandomTupleLaw d (Fin (count κ))).map fun tuple =>
        F.encSingleSecretMultiDDHInput ⟨κ, d, α • F.generator d, List.ofFn tuple⟩

/-- **Sub-exponential single-secret Multi-DDH (`Q`-fold `D₁`-MDDH)** ([BonehShoup2023], Exercise
10.11, p. 426; [JainLinSahai2021], §1.1 p. 2 and Definition 2.1 p. 5): the real and random
`SingleSecretMultiDDHInput` word ensembles with `count κ` pairs are sub-exponentially
indistinguishable against De Morgan circuits at a polynomially bounded bit width. -/
@[expose] def SubExpSingleSecretMultiDDH (setup : ℕ → PMF F.Desc) (count : ℕ → ℕ) : Prop :=
  ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
    SubExpCircuitIndistinguishable width
      (F.singleSecretMultiDDHRealWordEnsemble setup count)
      (F.singleSecretMultiDDHRandomWordEnsemble setup count)

/-- Uniform polynomial word-length upper bound for `F.encSingleSecretMultiDDHInput` given
description-length bound `descLen` and pair-count schedule `count`. -/
noncomputable def singleSecretMultiDDHWordWidth (descLen count : ℕ → ℕ) (κ : ℕ) : ℕ :=
  let b := F.exists_length_encode_le.choose *
    (descLen κ + 1) ^ F.exists_length_encode_le.choose_spec.choose
  2 * κ + 2 * descLen κ + 2 * b + count κ * (6 * b + 3) + 3

/-- `singleSecretMultiDDHWordWidth` is polynomially bounded whenever `descLen` and `count` are. -/
theorem polynomiallyBounded_singleSecretMultiDDHWordWidth {descLen count : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descLen) (hcount : PolynomiallyBounded count) :
    PolynomiallyBounded (F.singleSecretMultiDDHWordWidth descLen count) := by
  unfold singleSecretMultiDDHWordWidth
  dsimp only
  fun_prop

private theorem length_encSingleSecretMultiDDHInput_le {descLen count : ℕ → ℕ}
    (x : F.SingleSecretMultiDDHInput)
    (hdesc : (F.encDesc x.groupParameters).length ≤ descLen x.secParam)
    (hpairs : x.pairs.length = count x.secParam) :
    (F.encSingleSecretMultiDDHInput x).length ≤
      F.singleSecretMultiDDHWordWidth descLen count x.secParam := by
  set b := F.exists_length_encode_le.choose *
    (descLen x.secParam + 1) ^ F.exists_length_encode_le.choose_spec.choose with hb
  have helem (g : F.Carrier x.groupParameters) : (F.encode x.groupParameters g).length ≤ b :=
    F.encode_le_of_descLen hdesc g
  have hpairLen :
      (encList (F.encCarrierPair x.groupParameters) x.pairs).length ≤
        count x.secParam * (6 * b + 3) := by
    simpa only [hpairs] using F.length_encList_encCarrierPair_le x.pairs helem
  have hu := helem x.leftPublic
  have htotal : (F.encSingleSecretMultiDDHInput x).length =
      2 * x.secParam + 2 * (F.encDesc x.groupParameters).length +
        2 * (F.encode x.groupParameters x.leftPublic).length +
        (encList (F.encCarrierPair x.groupParameters) x.pairs).length + 3 := by
    rw [F.encSingleSecretMultiDDHInput_apply]
    enc_len
  unfold singleSecretMultiDDHWordWidth
  dsimp only
  rw [← hb]
  omega

private theorem singleSecretMultiDDH_support_le {setup : ℕ → PMF F.Desc} {descLen count : ℕ → ℕ}
    {κ : ℕ} (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (tupleLaw : (d : F.Desc) → ZMod (F.order d) → PMF (Fin (count κ) → F.Carrier d × F.Carrier d)) :
    ∀ bs ∈ ((setup κ).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (tupleLaw d α).map fun tup =>
          F.encSingleSecretMultiDDHInput ⟨κ, d, α • F.generator d, List.ofFn tup⟩).support,
      bs.length ≤ F.singleSecretMultiDDHWordWidth descLen count κ := by
  intro bs hbs
  supp_cases hbs with ⟨d, hd, α, tup, -, rfl⟩
  exact F.length_encSingleSecretMultiDDHInput_le _ (hdesc d hd) (by simp)

/-- Executable PPT sampler turning `(count, x)` into a `SingleSecretMultiDDHInput` of `count`
rerandomized pairs via `ddhFixedURerandomizeComp`. -/
@[expose] noncomputable def sampleSingleSecretMultiDDHInput (input : ℕ × F.DDHInput) :
    ProbComp F.SingleSecretMultiDDHInput := do
  let pairs ← OracleComp.replicate input.1
    (F.ddhFixedURerandomizeComp input.2.secParam input.2.groupParameters
      input.2.leftPublic input.2.rightPublic input.2.candidateShared)
  return ⟨input.2.secParam, input.2.groupParameters, input.2.leftPublic, pairs⟩

/-- `sampleSingleSecretMultiDDHInput` is uniform strict PPT with unary `count`. -/
theorem isPPTOn_sampleSingleSecretMultiDDHInput :
    IsPPTOn (encProd encUnary F.encDDHInput) F.encSingleSecretMultiDDHInput
      F.sampleSingleSecretMultiDDHInput := by
  let encRaw := encProd encUnary (encProd F.encDesc
    (encProd encBits (encList (encProd encBits encBits))))
  have _ := isPPTOn_encode_ddhFixedURerandomizeComp (F := F)
    (enc := encProd encUnary F.encDDHInput)
    (d := fun q : ℕ × F.DDHInput => q.2.groupParameters)
    (n := fun q => q.2.secParam) (u := fun q => q.2.leftPublic)
    (v := fun q => q.2.rightPublic) (w := fun q => q.2.candidateShared)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  let sampRaw : ℕ × F.DDHInput →
      ProbComp (ℕ × F.Desc × List Bool × List (List Bool × List Bool)) := fun q => do
    let pairs ← OracleComp.replicate q.1
      ((fun p => (F.encode q.2.groupParameters p.1, F.encode q.2.groupParameters p.2)) <$>
        F.ddhFixedURerandomizeComp q.2.secParam q.2.groupParameters
          q.2.leftPublic q.2.rightPublic q.2.candidateShared)
    return (q.2.secParam, q.2.groupParameters, F.encode q.2.groupParameters q.2.leftPublic, pairs)
  have hsampRaw : IsPPTOn (encProd encUnary F.encDDHInput) encRaw sampRaw := by
    realize_ppt [sampRaw]
  refine isPPTOn_iff_encoded.mpr ((isPPTOn_iff_encoded.mp hsampRaw).congr fun q => ?_)
  simp only [sampRaw, sampleSingleSecretMultiDDHInput, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.map_bind, Function.comp_def, OracleComp.replicate_map, PMF.bind_map,
    PMF.pure_map, F.encSingleSecretMultiDDHInput_apply, encRaw, encProd_apply,
    F.encList_encCarrierPair]
  rfl

private theorem sampleSingleSecretMultiDDHInput_support_le {setup : ℕ → PMF F.Desc}
    {descLen count : ℕ → ℕ} {κ : ℕ}
    (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (tupleLaw : (d : F.Desc) → PMF (F.Carrier d × F.Carrier d × F.Carrier d)) :
    ∀ q ∈ ((F.ddhInputLaw setup tupleLaw κ).map (count κ, ·)).support,
      ∀ y ∈ (ProbComp.eval (F.sampleSingleSecretMultiDDHInput q)).support,
        (F.encSingleSecretMultiDDHInput y).length ≤
          F.singleSecretMultiDDHWordWidth descLen count κ := by
  intro q hq y hy
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
  supp_cases hx [ddhInputLaw] with ⟨d, hd, ⟨u, v, w⟩, -, rfl⟩
  supp_cases hy [sampleSingleSecretMultiDDHInput] with ⟨pairs, hpairs, rfl⟩
  exact F.length_encSingleSecretMultiDDHInput_le _ (hdesc d hd)
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hpairs).1

/-- **Tight concrete circuit reduction for single-secret Multi-DDH (`Q`-fold `D₁`-MDDH)**:
there is a monotone polynomially bounded circuit-size overhead `p` (depending only on `F`) such
that, for any pair-count schedule `count`, any concrete `CircuitIndistinguishableAt` bound for DDH
at size `sizeBound + p (2 * count κ + 1 + wIn + wOut)` implies
`CircuitIndistinguishableAt wOut sizeBound` for `count`-pair single-secret Multi-DDH with tight
error `err + E[1 / q] + (4 * count κ) / 2 ^ κ` (independent of `count` on the `err` term). -/
theorem circuitIndistinguishableAt_singleSecretMultiDDH_of_ddh :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {setup : ℕ → PMF F.Desc} {descLen count : ℕ → ℕ} {κ wIn sizeBound : ℕ} {err : ℝ≥0},
        (∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ) →
        CircuitIndistinguishableAt wIn
          (sizeBound + p (2 * count κ + 1 + wIn +
            F.singleSecretMultiDDHWordWidth descLen count κ)) err
          (F.ddhRealWordEnsemble setup κ) (F.ddhRandomWordEnsemble setup κ) →
        CircuitIndistinguishableAt (F.singleSecretMultiDDHWordWidth descLen count κ) sizeBound
          (err + F.expectedInvOrder setup κ + (4 * count κ : ℝ≥0) / (2 : ℝ≥0) ^ κ)
          (F.singleSecretMultiDDHRealWordEnsemble setup count κ)
          (F.singleSecretMultiDDHRandomWordEnsemble setup count κ) := by
  obtain ⟨p₀, hp₀Poly, hp₀Mono, hp₀⟩ :=
    circuitIndistinguishableAt_bind_isPPTOn F.isPPTOn_sampleSingleSecretMultiDDHInput
  refine ⟨fun n => p₀ n + 2, by fun_prop, fun a b hab => Nat.add_le_add_right (hp₀Mono hab) 2,
    fun {setup descLen count κ wIn sizeBound err} hdesc hind => ?_⟩
  set wOut := F.singleSecretMultiDDHWordWidth descLen count κ
  have hprefInd : CircuitIndistinguishableAt (2 * count κ + 1 + wIn)
      (sizeBound + p₀ (2 * count κ + 1 + wIn + wOut)) err
      (((F.ddhInputLaw setup F.ddhRealTupleLaw κ).map (count κ, ·)).map
        (encProd encUnary F.encDDHInput))
      (((F.ddhInputLaw setup F.ddhRandomTupleLaw κ).map (count κ, ·)).map
        (encProd encUnary F.encDDHInput)) := by
    simpa only [PMF.map_comp, Function.comp_def, encProd_apply, ← F.map_ddhInputLaw_real,
      ← F.map_ddhInputLaw_random] using
      circuitIndistinguishableAt_map_append (Cslib.Encoding.delimit (encUnary (count κ)))
        (by enc_len) (hind.mono (by dsimp only; omega) le_rfl)
  have hmid := hp₀
    (F.sampleSingleSecretMultiDDHInput_support_le hdesc F.ddhRealTupleLaw)
    (F.sampleSingleSecretMultiDDHInput_support_le hdesc F.ddhRandomTupleLaw) hprefInd
  refine ⟨F.singleSecretMultiDDH_support_le hdesc (fun d α => F.multiDDHRealTupleLaw d _ α),
    F.singleSecretMultiDDH_support_le hdesc (fun d _ => F.multiDDHRandomTupleLaw d _),
    fun D hD => ?_⟩
  let f : List Bool → Bool := fun bs => D.eval interpretation (toFixedBitString wOut bs) 0
  let dist : F.SingleSecretMultiDDHDistinguisher :=
    fun n d u pairs => pure (f (F.encSingleSecretMultiDDHInput ⟨n, d, u, pairs⟩))
  have hreal : (F.singleSecretMultiDDHRealWordEnsemble setup count κ).map f =
      F.singleSecretMultiDDHRealGame setup count dist κ := by
    simp [singleSecretMultiDDHRealWordEnsemble, singleSecretMultiDDHRealGame, dist,
      PMF.monad_bind_eq_bind, Function.comp_def, PMF.map]
  have hrand : (F.singleSecretMultiDDHRandomWordEnsemble setup count κ).map f =
      F.singleSecretMultiDDHRandomGame setup count dist κ := by
    simp [singleSecretMultiDDHRandomWordEnsemble, singleSecretMultiDDHRandomGame, dist,
      PMF.monad_bind_eq_bind, Function.comp_def, PMF.map]
  have hddhR : F.ddhRealGame setup (F.singleSecretMultiDDHToDDHDistinguisher count dist) κ =
      (((F.ddhInputLaw setup F.ddhRealTupleLaw κ).map (count κ, ·)).bind fun q =>
        (ProbComp.eval (F.sampleSingleSecretMultiDDHInput q)).map
          F.encSingleSecretMultiDDHInput).map f := by
    simp [ddhRealGame_eq, Game.withSetup, ddhRealExperiment, ddhInputLaw, ddhRealTupleLaw,
      sampleSingleSecretMultiDDHInput, singleSecretMultiDDHToDDHDistinguisher, dist,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.map]
  have hddhU : F.ddhRandomGame setup (F.singleSecretMultiDDHToDDHDistinguisher count dist) κ =
      (((F.ddhInputLaw setup F.ddhRandomTupleLaw κ).map (count κ, ·)).bind fun q =>
        (ProbComp.eval (F.sampleSingleSecretMultiDDHInput q)).map
          F.encSingleSecretMultiDDHInput).map f := by
    simp [ddhRandomGame_eq, Game.withSetup, ddhRandomExperiment, ddhInputLaw, ddhRandomTupleLaw,
      sampleSingleSecretMultiDDHInput, singleSecretMultiDDHToDDHDistinguisher, dist,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Function.comp_def, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.map]
  change Game.advantage ((F.singleSecretMultiDDHRealWordEnsemble setup count κ).map f)
    ((F.singleSecretMultiDDHRandomWordEnsemble setup count κ).map f) ≤ _
  rw [hreal, hrand]
  refine (F.advantage_singleSecretMultiDDHGame_le setup count dist κ).trans ?_
  rw [hddhR, hddhU, expectedInvOrder]
  have hmidD : Game.advantage _ _ ≤ err := hmid.2.2 D hD
  gcongr

/-- **Tight sub-exponential single-secret Multi-DDH (`Q`-fold `D₁`-MDDH) from `SubExpDDH`**
([BonehShoup2023], Exercise 10.11, p. 426; [JainLinSahai2021], §1.1 p. 2, Def. 2.1 p. 5) for any
polynomially bounded pair-count schedule `count`. -/
theorem SubExpDDH.subExpSingleSecretMultiDDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {count : ℕ → ℕ}
    (hDDH : F.SubExpDDH setup)
    (hcount : PolynomiallyBounded count) :
    F.SubExpSingleSecretMultiDDH setup count := by
  obtain ⟨wIn, hwInPoly, d, hsub, hinv⟩ := hDDH.exists_width_exp_and_expected_inv_order_le
  set wOut := F.singleSecretMultiDDHWordWidth wIn count
  have hwOutPoly : PolynomiallyBounded wOut :=
    F.polynomiallyBounded_singleSecretMultiDDHWordWidth hwInPoly hcount
  obtain ⟨p, hpPoly, -, hp⟩ := F.circuitIndistinguishableAt_singleSecretMultiDDH_of_ddh
  have hdesc (κ : ℕ) : ∀ desc ∈ (setup κ).support, (F.encDesc desc).length ≤ wIn κ :=
    fun desc hd => F.length_encDesc_le_of_ddhWidth (hsub.2.1 κ) hd
  refine ⟨wOut, hwOutPoly, d + 1, subExp_of_concrete_poly_reduction
    (overhead := fun κ => p (2 * count κ + 1 + wIn κ + wOut κ)) (loss := fun _ => 1)
    (invScale := fun _ => 2) (sampPoly := fun κ => 4 * count κ) hsub
    (fun κ => F.singleSecretMultiDDH_support_le (hdesc κ)
      (fun desc α => F.multiDDHRealTupleLaw desc _ α))
    (fun κ => F.singleSecretMultiDDH_support_le (hdesc κ)
      (fun desc _ => F.multiDDHRandomTupleLaw desc _))
    (hpPoly.comp (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop) ?_⟩
  filter_upwards [hinv] with κ hκInv sizeBound err hind
  refine (hp (hdesc κ) hind).mono le_rfl ?_
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.cast_mul]
  gcongr

/-! #### 2. Full two-parameter `(n, m)` Multi-DDH (I) - tight random self-reduction -/

/-- Real word ensemble for two-parameter `(n, m)` Multi-DDH (I) encoded via
`F.encMultiDDHInput`. -/
@[expose] noncomputable def multiDDHRealWordEnsemble (setup : ℕ → PMF F.Desc)
    (secretCount pairCount : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  (setup κ).bind fun d =>
    (PMF.iid (F.multiDDHRealBlockLaw d (pairCount κ)) (secretCount κ)).map fun blocks =>
      F.encMultiDDHInput ⟨κ, d, List.ofFn blocks⟩

/-- Random word ensemble for two-parameter `(n, m)` Multi-DDH (I) encoded via
`F.encMultiDDHInput`. -/
@[expose] noncomputable def multiDDHRandomWordEnsemble (setup : ℕ → PMF F.Desc)
    (secretCount pairCount : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  (setup κ).bind fun d =>
    (PMF.iid (F.multiDDHRandomBlockLaw d (pairCount κ)) (secretCount κ)).map fun blocks =>
      F.encMultiDDHInput ⟨κ, d, List.ofFn blocks⟩

/-- **Sub-exponential two-parameter `(n, m)` Multi-DDH (I)** ([BonehShoup2023], Exercise 10.11,
p. 426; [JainLinSahai2021], §1.1 p. 2 and Definition 2.1 p. 5): the real and random
`MultiDDHInput` word ensembles with `secretCount κ` secrets and `pairCount κ` pairs per secret
are sub-exponentially indistinguishable against De Morgan circuits at a polynomially bounded
bit width. -/
@[expose] def SubExpMultiDDH (setup : ℕ → PMF F.Desc) (secretCount pairCount : ℕ → ℕ) : Prop :=
  ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
    SubExpCircuitIndistinguishable width
      (F.multiDDHRealWordEnsemble setup secretCount pairCount)
      (F.multiDDHRandomWordEnsemble setup secretCount pairCount)

/-- Uniform polynomial word-length upper bound for `F.encMultiDDHInput` given `descLen`,
`secretCount`, and `pairCount`. -/
noncomputable def multiDDHWordWidth (descLen secretCount pairCount : ℕ → ℕ) (κ : ℕ) : ℕ :=
  let b := F.exists_length_encode_le.choose *
    (descLen κ + 1) ^ F.exists_length_encode_le.choose_spec.choose
  2 * κ + 2 * descLen κ + secretCount κ * (4 * b + 2 * pairCount κ * (6 * b + 3) + 3) + 2

/-- `multiDDHWordWidth` is polynomially bounded whenever `descLen`, `secretCount`, and `pairCount`
are. -/
theorem polynomiallyBounded_multiDDHWordWidth {descLen secretCount pairCount : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descLen) (hsecret : PolynomiallyBounded secretCount)
    (hpair : PolynomiallyBounded pairCount) :
    PolynomiallyBounded (F.multiDDHWordWidth descLen secretCount pairCount) := by
  unfold multiDDHWordWidth
  dsimp only
  fun_prop

private theorem length_encMultiDDHInput_le {descLen secretCount pairCount : ℕ → ℕ}
    (x : F.MultiDDHInput)
    (hdesc : (F.encDesc x.groupParameters).length ≤ descLen x.secParam)
    (hblocks : x.blocks.length = secretCount x.secParam)
    (hpairs : ∀ blk ∈ x.blocks, blk.2.length = pairCount x.secParam) :
    (F.encMultiDDHInput x).length ≤
      F.multiDDHWordWidth descLen secretCount pairCount x.secParam := by
  set b := F.exists_length_encode_le.choose *
    (descLen x.secParam + 1) ^ F.exists_length_encode_le.choose_spec.choose with hb
  have helem (g : F.Carrier x.groupParameters) : (F.encode x.groupParameters g).length ≤ b :=
    F.encode_le_of_descLen hdesc g
  have hblkLen :
      (encList (F.encMultiDDHBlock x.groupParameters) x.blocks).length ≤
        secretCount x.secParam * (4 * b + 2 * pairCount x.secParam * (6 * b + 3) + 3) := by
    have h1 := length_encList_le (F.encMultiDDHBlock x.groupParameters) x.blocks
      (b := 2 * b + pairCount x.secParam * (6 * b + 3) + 1) fun blk hblk => by
        rw [F.encMultiDDHBlock_apply]
        have hpLen : (encList (F.encCarrierPair x.groupParameters) blk.2).length ≤
            pairCount x.secParam * (6 * b + 3) := by
          simpa only [hpairs blk hblk] using F.length_encList_encCarrierPair_le blk.2 helem
        have hu := helem blk.1
        have hl : (encProd encBits encBits (F.encode x.groupParameters blk.1,
            encList (F.encCarrierPair x.groupParameters) blk.2)).length =
          2 * (F.encode x.groupParameters blk.1).length +
            (encList (F.encCarrierPair x.groupParameters) blk.2).length + 1 := by enc_len
        omega
    rw [hblocks] at h1
    have hstep : 2 * (2 * b + pairCount x.secParam * (6 * b + 3) + 1) + 1 =
        4 * b + 2 * pairCount x.secParam * (6 * b + 3) + 3 := by ring
    simpa only [hstep] using h1
  have htotal : (F.encMultiDDHInput x).length =
      2 * x.secParam + 2 * (F.encDesc x.groupParameters).length +
        (encList (F.encMultiDDHBlock x.groupParameters) x.blocks).length + 2 := by
    rw [F.encMultiDDHInput_apply]
    enc_len
  unfold multiDDHWordWidth
  dsimp only
  rw [← hb]
  omega

private theorem multiDDH_support_le {setup : ℕ → PMF F.Desc}
    {descLen secretCount pairCount : ℕ → ℕ} {κ : ℕ}
    (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (blockLaw : (d : F.Desc) → PMF (F.Carrier d × List (F.Carrier d × F.Carrier d)))
    (hblock : ∀ d blk, blk ∈ (blockLaw d).support → blk.2.length = pairCount κ) :
    ∀ bs ∈ ((setup κ).bind fun d =>
        (PMF.iid (blockLaw d) (secretCount κ)).map fun blks =>
          F.encMultiDDHInput ⟨κ, d, List.ofFn blks⟩).support,
      bs.length ≤ F.multiDDHWordWidth descLen secretCount pairCount κ := by
  intro bs hbs
  supp_cases hbs with ⟨d, hd, blks, hblks, rfl⟩
  refine F.length_encMultiDDHInput_le _ (hdesc d hd) (by simp) fun blk hblk => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hblk
  exact hblock d (blks i) ((PMF.mem_support_iid_iff _ _).mp hblks i)

private theorem mem_support_multiDDHBlockLaw_len {d : F.Desc} {m : ℕ}
    (law : ZMod (F.order d) → PMF (Fin m → F.Carrier d × F.Carrier d))
    {blk : F.Carrier d × List (F.Carrier d × F.Carrier d)}
    (h : blk ∈ ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (law α).bind fun tup => PMF.pure (α • F.generator d, List.ofFn tup)).support) :
    blk.2.length = m := by
  supp_cases h with ⟨α, tup, -, rfl⟩
  simp

private theorem mem_support_ddhShiftAndRerandomizeComp_len {m n : ℕ} {d : F.Desc}
    {u v w : F.Carrier d} {blk : F.Carrier d × List (F.Carrier d × F.Carrier d)}
    (h : blk ∈ (ProbComp.eval (F.ddhShiftAndRerandomizeComp m n d u v w)).support) :
    blk.2.length = m := by
  supp_cases h [ddhShiftAndRerandomizeComp] with ⟨ρ, -, pairs, hpairs, rfl⟩
  exact ((ProbComp.mem_support_replicate_iff _ _ _).mp hpairs).1

/-- Executable PPT sampler turning `(secretCount, pairCount, x)` into a `MultiDDHInput` of
`secretCount` blocks, each with `pairCount` rerandomized pairs via
`ddhShiftAndRerandomizeComp`. -/
@[expose] noncomputable def sampleMultiDDHInputWithDims (input : ℕ × ℕ × F.DDHInput) :
    ProbComp F.MultiDDHInput := do
  let (secretCount, pairCount, x) := input
  let blocks ← OracleComp.replicate secretCount
    (F.ddhShiftAndRerandomizeComp pairCount x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)
  return ⟨x.secParam, x.groupParameters, blocks⟩

/-- `sampleMultiDDHInputWithDims` is uniform strict PPT with unary `(secretCount, pairCount)`. -/
theorem isPPTOn_sampleMultiDDHInputWithDims :
    IsPPTOn (encProd encUnary (encProd encUnary F.encDDHInput)) F.encMultiDDHInput
      F.sampleMultiDDHInputWithDims := by
  let encIn := encProd encUnary (encProd encUnary F.encDDHInput)
  let encRaw := encProd encUnary (encProd F.encDesc
    (encList (encProd encBits (encList (encProd encBits encBits)))))
  have hddh : ComputableInPolyTime (fun q : ℕ × ℕ × F.DDHInput => q.2.2) encIn F.encDDHInput := by
    realize_ppt
  have _ := F.isPPTOn_sampleExp
    (F.encDDHInput_secParam_polyTime hddh) (F.encDDHInput_groupParameters_polyTime hddh)
  have hddh₁ : ComputableInPolyTime (fun q : (ℕ × ℕ × F.DDHInput) × ℕ => q.1.2.2)
      (encProd encIn encNat) F.encDDHInput := by
    realize_ppt
  have hshift := computableInPolyTime_encode_ddhShift
    (enc := encProd encIn encNat) (ρ := Prod.snd)
    (F.encDDHInput_groupParameters_polyTime hddh₁)
    (F.encDDHInput_leftPublic_polyTime hddh₁)
    (F.encDDHInput_rightPublic_polyTime hddh₁)
    (F.encDDHInput_candidateShared_polyTime hddh₁)
    (by realize_ppt)
  have _ := hshift.fst'
  have _ := isPPTOn_encode_ddhFixedURerandomizeComp (enc := encProd encIn encNat)
    (F.encDDHInput_secParam_polyTime hddh₁) (F.encDDHInput_groupParameters_polyTime hddh₁)
    hshift.fst' (F.encDDHInput_rightPublic_polyTime hddh₁) hshift.snd'
  let encBlock : ℕ × ℕ × F.DDHInput →
      ProbComp (List Bool × List (List Bool × List Bool)) := fun q => do
    let ρ ← F.sampleExp q.2.2.secParam q.2.2.groupParameters
    let pairs ← OracleComp.replicate q.2.1
      ((fun p => (F.encode q.2.2.groupParameters p.1, F.encode q.2.2.groupParameters p.2)) <$>
        F.ddhFixedURerandomizeComp q.2.2.secParam q.2.2.groupParameters
          (F.ddhShift q.2.2.groupParameters q.2.2.leftPublic q.2.2.rightPublic
            q.2.2.candidateShared ρ).1
          q.2.2.rightPublic
          (F.ddhShift q.2.2.groupParameters q.2.2.leftPublic q.2.2.rightPublic
            q.2.2.candidateShared ρ).2)
    return (F.encode q.2.2.groupParameters
      (F.ddhShift q.2.2.groupParameters q.2.2.leftPublic q.2.2.rightPublic
        q.2.2.candidateShared ρ).1, pairs)
  have _ : IsPPTOn encIn (encProd encBits (encList (encProd encBits encBits))) encBlock := by
    realize_ppt [encBlock]
  let sampRaw : ℕ × ℕ × F.DDHInput →
      ProbComp (ℕ × F.Desc × List (List Bool × List (List Bool × List Bool))) := fun q => do
    let blocks ← OracleComp.replicate q.1 (encBlock q)
    return (q.2.2.secParam, q.2.2.groupParameters, blocks)
  have hsampRaw : IsPPTOn encIn encRaw sampRaw := by realize_ppt [sampRaw]
  refine isPPTOn_iff_encoded.mpr ((isPPTOn_iff_encoded.mp hsampRaw).congr fun q => ?_)
  have hblkEq : ((fun (b : F.Carrier q.2.2.groupParameters ×
        List (F.Carrier q.2.2.groupParameters × F.Carrier q.2.2.groupParameters)) =>
      (F.encode q.2.2.groupParameters b.1, b.2.map fun p =>
        (F.encode q.2.2.groupParameters p.1, F.encode q.2.2.groupParameters p.2))) <$>
      F.ddhShiftAndRerandomizeComp q.2.1 q.2.2.secParam q.2.2.groupParameters
        q.2.2.leftPublic q.2.2.rightPublic q.2.2.candidateShared) = encBlock q := by
    unfold ddhShiftAndRerandomizeComp
    simp [encBlock, OracleComp.replicate_map]
  simp only [sampRaw, sampleMultiDDHInputWithDims, ← hblkEq, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.map_bind, Function.comp_def, OracleComp.replicate_map, PMF.bind_map,
    PMF.pure_map, F.encMultiDDHInput_apply, encRaw, encProd_apply, F.encList_encMultiDDHBlock]
  rfl

private theorem sampleMultiDDHInputWithDims_support_le {setup : ℕ → PMF F.Desc}
    {descLen secretCount pairCount : ℕ → ℕ} {κ : ℕ}
    (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (tupleLaw : (d : F.Desc) → PMF (F.Carrier d × F.Carrier d × F.Carrier d)) :
    ∀ q ∈ ((F.ddhInputLaw setup tupleLaw κ).map (secretCount κ, pairCount κ, ·)).support,
      ∀ y ∈ (ProbComp.eval (F.sampleMultiDDHInputWithDims q)).support,
        (F.encMultiDDHInput y).length ≤
          F.multiDDHWordWidth descLen secretCount pairCount κ := by
  intro q hq y hy
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
  supp_cases hx [ddhInputLaw] with ⟨d, hd, ⟨u, v, w⟩, -, rfl⟩
  supp_cases hy [sampleMultiDDHInputWithDims] with ⟨blocks, hblks, rfl⟩
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hblks
  exact F.length_encMultiDDHInput_le _ (hdesc d hd) hlen
    fun blk hblk => F.mem_support_ddhShiftAndRerandomizeComp_len (hmem blk hblk)

/-- **Tight concrete circuit reduction for two-parameter `(n, m)` Multi-DDH (I)**:
reuses `sampleMultiDDHInputWithDims` and `advantage_multiDDHGame_le` to achieve error
`err + E[1 / q] + (2 * secretCount κ * (1 + 2 * pairCount κ)) / 2 ^ κ` (tight `1 * err`) with
circuit-size overhead depending only on `F` and no computability requirement on `secretCount` or
`pairCount`. -/
theorem circuitIndistinguishableAt_multiDDH_of_ddh :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {setup : ℕ → PMF F.Desc} {descLen secretCount pairCount : ℕ → ℕ}
        {κ wIn sizeBound : ℕ} {err : ℝ≥0},
        (∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ) →
        CircuitIndistinguishableAt wIn
          (sizeBound + p (2 * secretCount κ + 2 * pairCount κ + 2 + wIn +
            F.multiDDHWordWidth descLen secretCount pairCount κ)) err
          (F.ddhRealWordEnsemble setup κ) (F.ddhRandomWordEnsemble setup κ) →
        CircuitIndistinguishableAt (F.multiDDHWordWidth descLen secretCount pairCount κ) sizeBound
          (err + F.expectedInvOrder setup κ +
            (2 * secretCount κ * (1 + 2 * pairCount κ) : ℝ≥0) / (2 : ℝ≥0) ^ κ)
          (F.multiDDHRealWordEnsemble setup secretCount pairCount κ)
          (F.multiDDHRandomWordEnsemble setup secretCount pairCount κ) := by
  obtain ⟨p₀, hp₀Poly, hp₀Mono, hp₀⟩ :=
    circuitIndistinguishableAt_bind_isPPTOn F.isPPTOn_sampleMultiDDHInputWithDims
  refine ⟨fun n => p₀ n + 2, by fun_prop, fun a b hab => Nat.add_le_add_right (hp₀Mono hab) 2,
    fun {setup descLen secretCount pairCount κ wIn sizeBound err} hdesc hind => ?_⟩
  set wOut := F.multiDDHWordWidth descLen secretCount pairCount κ
  have hprefInd : CircuitIndistinguishableAt (2 * secretCount κ + 2 * pairCount κ + 2 + wIn)
      (sizeBound + p₀ (2 * secretCount κ + 2 * pairCount κ + 2 + wIn + wOut)) err
      (((F.ddhInputLaw setup F.ddhRealTupleLaw κ).map (secretCount κ, pairCount κ, ·)).map
        (encProd encUnary (encProd encUnary F.encDDHInput)))
      (((F.ddhInputLaw setup F.ddhRandomTupleLaw κ).map (secretCount κ, pairCount κ, ·)).map
        (encProd encUnary (encProd encUnary F.encDDHInput))) := by
    simpa only [PMF.map_comp, Function.comp_def, encProd_apply, List.append_assoc,
      ← F.map_ddhInputLaw_real, ← F.map_ddhInputLaw_random] using
      circuitIndistinguishableAt_map_append
        (Cslib.Encoding.delimit (encUnary (secretCount κ)) ++
          Cslib.Encoding.delimit (encUnary (pairCount κ)))
        (by enc_len) (hind.mono (by dsimp only; omega) le_rfl)
  have hmid := hp₀
    (F.sampleMultiDDHInputWithDims_support_le hdesc F.ddhRealTupleLaw)
    (F.sampleMultiDDHInputWithDims_support_le hdesc F.ddhRandomTupleLaw) hprefInd
  refine ⟨F.multiDDH_support_le hdesc _ (fun d _ h => F.mem_support_multiDDHBlockLaw_len _ h),
    F.multiDDH_support_le hdesc _ (fun d _ h => F.mem_support_multiDDHBlockLaw_len _ h),
    fun D hD => ?_⟩
  let f : List Bool → Bool := fun bs => D.eval interpretation (toFixedBitString wOut bs) 0
  let dist : F.MultiDDHDistinguisher :=
    fun n d blks => pure (f (F.encMultiDDHInput ⟨n, d, blks⟩))
  have hreal : (F.multiDDHRealWordEnsemble setup secretCount pairCount κ).map f =
      F.multiDDHRealGame setup secretCount pairCount dist κ := by
    simp [multiDDHRealWordEnsemble, multiDDHRealGame, dist, PMF.monad_bind_eq_bind,
      Function.comp_def, PMF.map]
  have hrand : (F.multiDDHRandomWordEnsemble setup secretCount pairCount κ).map f =
      F.multiDDHRandomGame setup secretCount pairCount dist κ := by
    simp [multiDDHRandomWordEnsemble, multiDDHRandomGame, dist, PMF.monad_bind_eq_bind,
      Function.comp_def, PMF.map]
  have hddhR : F.ddhRealGame setup (F.multiDDHToDDHDistinguisher secretCount pairCount dist) κ =
      (((F.ddhInputLaw setup F.ddhRealTupleLaw κ).map (secretCount κ, pairCount κ, ·)).bind fun q =>
        (ProbComp.eval (F.sampleMultiDDHInputWithDims q)).map F.encMultiDDHInput).map f := by
    simp [ddhRealGame_eq, Game.withSetup, ddhRealExperiment, ddhInputLaw, ddhRealTupleLaw,
      sampleMultiDDHInputWithDims, multiDDHToDDHDistinguisher, dist, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, Function.comp_def, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map]
  have hddhU : F.ddhRandomGame setup (F.multiDDHToDDHDistinguisher secretCount pairCount dist) κ =
      (((F.ddhInputLaw setup F.ddhRandomTupleLaw κ).map (secretCount κ, pairCount κ, ·)).bind
        fun q =>
          (ProbComp.eval (F.sampleMultiDDHInputWithDims q)).map F.encMultiDDHInput).map f := by
    simp [ddhRandomGame_eq, Game.withSetup, ddhRandomExperiment, ddhInputLaw, ddhRandomTupleLaw,
      sampleMultiDDHInputWithDims, multiDDHToDDHDistinguisher, dist, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, Function.comp_def, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map]
  change Game.advantage ((F.multiDDHRealWordEnsemble setup secretCount pairCount κ).map f)
    ((F.multiDDHRandomWordEnsemble setup secretCount pairCount κ).map f) ≤ _
  rw [hreal, hrand]
  refine (F.advantage_multiDDHGame_le setup secretCount pairCount dist κ).trans ?_
  rw [hddhR, hddhU, expectedInvOrder]
  have hmidD : Game.advantage _ _ ≤ err := hmid.2.2 D hD
  gcongr

/-- **Tight sub-exponential two-parameter `(n, m)` Multi-DDH (I) from `SubExpDDH`**
([BonehShoup2023], Exercise 10.11, p. 426; [JainLinSahai2021], §1.1 p. 2, Def. 2.1 p. 5) for any
polynomially bounded `secretCount` and `pairCount`. -/
theorem SubExpDDH.subExpMultiDDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {secretCount pairCount : ℕ → ℕ}
    (hDDH : F.SubExpDDH setup)
    (hsecret : PolynomiallyBounded secretCount)
    (hpair : PolynomiallyBounded pairCount) :
    F.SubExpMultiDDH setup secretCount pairCount := by
  obtain ⟨wIn, hwInPoly, d, hsub, hinv⟩ := hDDH.exists_width_exp_and_expected_inv_order_le
  set wOut := F.multiDDHWordWidth wIn secretCount pairCount
  have hwOutPoly : PolynomiallyBounded wOut :=
    F.polynomiallyBounded_multiDDHWordWidth hwInPoly hsecret hpair
  obtain ⟨p, hpPoly, -, hp⟩ := F.circuitIndistinguishableAt_multiDDH_of_ddh
  have hdesc (κ : ℕ) : ∀ desc ∈ (setup κ).support, (F.encDesc desc).length ≤ wIn κ :=
    fun desc hd => F.length_encDesc_le_of_ddhWidth (hsub.2.1 κ) hd
  refine ⟨wOut, hwOutPoly, d + 1, subExp_of_concrete_poly_reduction
    (overhead := fun κ => p (2 * secretCount κ + 2 * pairCount κ + 2 + wIn κ + wOut κ))
    (loss := fun _ => 1) (invScale := fun _ => 2)
    (sampPoly := fun κ => 2 * secretCount κ * (1 + 2 * pairCount κ)) hsub
    (fun κ => F.multiDDH_support_le (hdesc κ) _
      (fun _ _ h => F.mem_support_multiDDHBlockLaw_len _ h))
    (fun κ => F.multiDDH_support_le (hdesc κ) _
      (fun _ _ h => F.mem_support_multiDDHBlockLaw_len _ h))
    (hpPoly.comp (by fun_prop)) (by fun_prop) (by fun_prop) (by fun_prop) ?_⟩
  filter_upwards [hinv] with κ hκInv sizeBound err hind
  refine (hp (hdesc κ) hind).mono le_rfl ?_
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add]
  gcongr

/-! #### 3. General `(rows, cols)` `k = 1` Matrix-DDH (`MDDH`) via `Hybrid` -/

/-- Input of a `(rows, cols)` `k = 1` Matrix-DDH distinguisher: security parameter, group
description `d`, rank-1 column basis `[a_0 • g, …, a_{rows-1} • g]`, and `cols` matrix columns
each of length `rows` (either `[(s_j * a_i) • g]` or uniform `[u_{i,j} • g]`). -/
structure MDDHInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Public column basis `A • g = [a_0 • g, …, a_{rows-1} • g]`. -/
  colBasis : List (F.Carrier groupParameters)
  /-- Matrix columns `M_0, …, M_{cols-1}`, each of length `rows`. -/
  matrixCols : List (List (F.Carrier groupParameters))

/-- Canonical bit-string encoding of `F.MDDHInput`. -/
enc_structure encMDDHInput (F : PrimeOrderGroupFamily) : MDDHInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  colBasis : (encList (F.encodeEmbedding groupParameters)) using
    ((encList (F.encodeEmbedding groupParameters)).injective),
  matrixCols : (encList (encList (F.encodeEmbedding groupParameters))) using
    ((encList (encList (F.encodeEmbedding groupParameters))).injective)

/-- Distribution of one real rank-1 MDDH column `[(s * a_i) • g]` for fixed basis `a`. -/
@[expose] noncomputable def mddhRealColLaw (d : F.Desc) {rows : ℕ}
    (a : Fin rows → ZMod (F.order d)) : PMF (List (F.Carrier d)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).map fun s =>
    List.ofFn fun i => (s * a i) • F.generator d

/-- Distribution of one uniform MDDH column `[u_i • g]` of length `rows`. -/
@[expose] noncomputable def mddhUniformColLaw (d : F.Desc) (rows : ℕ) :
    PMF (List (F.Carrier d)) :=
  (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) rows).map fun u =>
    List.ofFn fun i => u i • F.generator d

/-- Hybrid `k = 1` MDDH column-matrix law with `step` uniform columns followed by `cols - step`
real rank-1 columns sharing basis `a`. -/
@[expose] noncomputable def mddhHybridColsLaw (d : F.Desc) (rows cols step : ℕ)
    (a : Fin rows → ZMod (F.order d)) : PMF (List (List (F.Carrier d))) :=
  (PMF.iid (F.mddhUniformColLaw d rows) step).bind fun pref =>
    (PMF.iid (F.mddhRealColLaw d a) (cols - step)).map fun suff =>
      List.ofFn pref ++ List.ofFn suff

/-- Hybrid `(rows, cols)` `k = 1` MDDH word ensemble at index `step`. -/
@[expose] noncomputable def mddhHybridWordEnsemble (setup : ℕ → PMF F.Desc)
    (rows cols : ℕ → ℕ) (κ step : ℕ) : PMF (List Bool) :=
  (setup κ).bind fun d =>
    (PMF.uniformOfFintype (Fin (rows κ) → ZMod (F.order d))).bind fun a =>
      (F.mddhHybridColsLaw d (rows κ) (cols κ) step a).map fun mat =>
        F.encMDDHInput ⟨κ, d, List.ofFn (fun i => a i • F.generator d), mat⟩

/-- Real `(rows, cols)` `k = 1` Matrix-DDH word ensemble (`step = 0`, all `cols κ` columns are
rank-1 multiples `(s_j * a_i) • g` of the shared basis `a • g`). -/
@[expose] noncomputable def mddhRealWordEnsemble (setup : ℕ → PMF F.Desc)
    (rows cols : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  F.mddhHybridWordEnsemble setup rows cols κ 0

/-- Random `(rows, cols)` `k = 1` Matrix-DDH word ensemble (`step = cols κ`, all `cols κ` columns
are independent uniform vectors in `(F.Carrier d)^(rows κ)`). -/
@[expose] noncomputable def mddhRandomWordEnsemble (setup : ℕ → PMF F.Desc)
    (rows cols : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  F.mddhHybridWordEnsemble setup rows cols κ (cols κ)

/-- **Sub-exponential `(rows, cols)` `k = 1` Matrix-DDH (`SubExpMDDH`)**: novel to this library,
stating sub-exponential De Morgan circuit indistinguishability at a polynomially bounded width
between the real rank-1 matrix ensemble `(A • g, (A ⊗ S) • g)` and the random matrix ensemble
`(A • g, U • g)` encoded via `encMDDHInput`. Unconditionally proved from `SubExpDDH` for any
polynomially bounded `rows` and `cols` (`SubExpDDH.subExpMDDH`) via tight
`SubExpSingleSecretMultiDDH` ([BonehShoup2023], Exercise 10.11, p. 426) and a `cols`-step hybrid,
and from `SubExpSXDH` in both source groups (`SubExpSXDH.subExpMDDH_left`,
`SubExpSXDH.subExpMDDH_right`). -/
@[expose] def SubExpMDDH (setup : ℕ → PMF F.Desc) (rows cols : ℕ → ℕ) : Prop :=
  ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
    SubExpCircuitIndistinguishable width
      (F.mddhRealWordEnsemble setup rows cols)
      (F.mddhRandomWordEnsemble setup rows cols)

/-- Uniform polynomial word-length upper bound for `F.encMDDHInput` given `descLen`, `rows`, and
`cols`. -/
noncomputable def mddhWordWidth (descLen rows cols : ℕ → ℕ) (κ : ℕ) : ℕ :=
  let b := F.exists_length_encode_le.choose *
    (descLen κ + 1) ^ F.exists_length_encode_le.choose_spec.choose
  2 * κ + 2 * descLen κ + 2 * (rows κ * (2 * b + 1)) +
    cols κ * (2 * (rows κ * (2 * b + 1)) + 1) + 3

/-- `mddhWordWidth` is polynomially bounded whenever `descLen`, `rows`, and `cols` are. -/
theorem polynomiallyBounded_mddhWordWidth {descLen rows cols : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descLen) (hrows : PolynomiallyBounded rows)
    (hcols : PolynomiallyBounded cols) :
    PolynomiallyBounded (F.mddhWordWidth descLen rows cols) := by
  unfold mddhWordWidth
  dsimp only
  fun_prop

private theorem length_encMDDHInput_le {descLen rows cols : ℕ → ℕ} (x : F.MDDHInput)
    (hdesc : (F.encDesc x.groupParameters).length ≤ descLen x.secParam)
    (hbasis : x.colBasis.length = rows x.secParam)
    (hcols : x.matrixCols.length = cols x.secParam)
    (hrowLen : ∀ col ∈ x.matrixCols, col.length = rows x.secParam) :
    (F.encMDDHInput x).length ≤ F.mddhWordWidth descLen rows cols x.secParam := by
  set b := F.exists_length_encode_le.choose *
    (descLen x.secParam + 1) ^ F.exists_length_encode_le.choose_spec.choose with hb
  have helem (g : F.Carrier x.groupParameters) : (F.encode x.groupParameters g).length ≤ b :=
    F.encode_le_of_descLen hdesc g
  have hcolBound (l : List (F.Carrier x.groupParameters)) (hl : l.length = rows x.secParam) :
      (encList (F.encodeEmbedding x.groupParameters) l).length ≤ rows x.secParam * (2 * b + 1) := by
    simpa only [hl] using length_encList_le (F.encodeEmbedding x.groupParameters) l (b := b)
      fun g _ => helem g
  have hbLen := hcolBound x.colBasis hbasis
  have hmLen :
      (encList (encList (F.encodeEmbedding x.groupParameters)) x.matrixCols).length ≤
        cols x.secParam * (2 * (rows x.secParam * (2 * b + 1)) + 1) := by
    simpa only [hcols] using length_encList_le (encList (F.encodeEmbedding x.groupParameters))
      x.matrixCols (b := rows x.secParam * (2 * b + 1)) fun col hc => hcolBound col (hrowLen col hc)
  have htotal : (F.encMDDHInput x).length =
      2 * x.secParam + 2 * (F.encDesc x.groupParameters).length +
        2 * (encList (F.encodeEmbedding x.groupParameters) x.colBasis).length +
        (encList (encList (F.encodeEmbedding x.groupParameters)) x.matrixCols).length + 3 := by
    rw [F.encMDDHInput_apply]
    enc_len
  unfold mddhWordWidth
  dsimp only
  rw [← hb]
  omega

private theorem mddhHybridWordEnsemble_support_le {setup : ℕ → PMF F.Desc}
    {descLen rows cols : ℕ → ℕ} {κ step : ℕ}
    (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (hs : step ≤ cols κ) :
    ∀ bs ∈ (F.mddhHybridWordEnsemble setup rows cols κ step).support,
      bs.length ≤ F.mddhWordWidth descLen rows cols κ := by
  intro bs hbs
  supp_cases hbs [mddhHybridWordEnsemble, mddhHybridColsLaw] with
    ⟨d, hd, a, mat, ⟨pref, hpref, suff, hsuff, rfl⟩, rfl⟩
  refine F.length_encMDDHInput_le _ (hdesc d hd) (by simp) (by simp; omega) fun col hcol => ?_
  rcases List.mem_append.mp hcol with hL | hR
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hL
    have hu := (PMF.mem_support_iid_iff _ _).mp hpref i
    supp_cases hu [mddhUniformColLaw] with ⟨u, -, hu'⟩
    rw [← hu']; simp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hR
    have hs' := (PMF.mem_support_iid_iff _ _).mp hsuff i
    supp_cases hs' [mddhRealColLaw] with ⟨s', hs''⟩
    rw [← hs'']; simp

private theorem pmf_iid_succ_map_ofFn_snoc {α : Type} (μ : PMF α) :
    ∀ k : ℕ,
      (PMF.iid μ (k + 1)).map List.ofFn =
        ((PMF.iid μ k).map List.ofFn).bind fun xs => μ.map fun x => xs ++ [x]
  | 0 => by
    simp [PMF.iid, List.ofFn_succ, List.ofFn_zero, PMF.map, Function.comp_def]
  | k + 1 => by
    have ih := pmf_iid_succ_map_ofFn_snoc μ k
    calc
      (PMF.iid μ (k + 2)).map List.ofFn
        = μ.bind fun a => ((PMF.iid μ (k + 1)).map List.ofFn).map (a :: ·) := by
          simp [PMF.iid, List.ofFn_succ, PMF.map, Function.comp_def]
      _ = μ.bind fun a => (((PMF.iid μ k).map List.ofFn).bind fun xs =>
            μ.map fun x => xs ++ [x]).map (a :: ·) := by rw [ih]
      _ = ((PMF.iid μ (k + 1)).map List.ofFn).bind fun xs => μ.map fun x => xs ++ [x] := by
          simp [PMF.iid, List.ofFn_succ, PMF.map, Function.comp_def]

/-- Executable PPT sampler for one uniform column of `rows` group elements via `F.sampleExp`. -/
@[expose] noncomputable def sampleUniformColComp (rows n : ℕ) (d : F.Desc) :
    ProbComp (List (F.Carrier d)) :=
  OracleComp.replicate rows (do
    let r ← F.sampleExp n d
    return (r : ZMod (F.order d)) • F.generator d)

/-- Executable PPT sampler for one real rank-1 column scaling `colBasis` by `s ← F.sampleExp`. -/
@[expose] noncomputable def sampleRealColComp (n : ℕ) (d : F.Desc) (colBasis : List (F.Carrier d)) :
    ProbComp (List (F.Carrier d)) := do
  let s ← F.sampleExp n d
  return colBasis.map fun g => (s : ZMod (F.order d)) • g

/-- Executable hybrid step turning `(rows, prefCols, suffCols, x)` into a `MDDHInput`: `prefCols`
approximate-uniform columns of length `rows`, the challenge column `pairs.map Prod.snd` at position
`prefCols`, and `suffCols` approximate-real columns scaled from `pairs.map Prod.fst`. -/
@[expose] noncomputable def mddhHybridStepComp
    (input : ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput) : ProbComp F.MDDHInput := do
  let (rows, prefCols, suffCols, x) := input
  let colBasis := x.pairs.map Prod.fst
  let midCol := x.pairs.map Prod.snd
  let pref ← OracleComp.replicate prefCols
    (F.sampleUniformColComp rows x.secParam x.groupParameters)
  let suff ← OracleComp.replicate suffCols
    (F.sampleRealColComp x.secParam x.groupParameters colBasis)
  return ⟨x.secParam, x.groupParameters, colBasis, pref ++ midCol :: suff⟩

private theorem encList_encodeEmbedding (d : F.Desc) (l : List (F.Carrier d)) :
    encList (F.encodeEmbedding d) l = encList encBits (l.map (F.encode d)) := by
  simp [encList, encodeEmbedding, List.flatMap_map, Function.comp_def]

private theorem encList_encList_encodeEmbedding (d : F.Desc) (mat : List (List (F.Carrier d))) :
    encList (encList (F.encodeEmbedding d)) mat =
      encList (encList encBits) (mat.map fun col => col.map (F.encode d)) := by
  simp [encList, encodeEmbedding, List.flatMap_map, Function.comp_def]

private theorem computableInPolyTime_mddhStepInput :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput => p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encUnary F.encSingleSecretMultiDDHInput)))
      F.encSingleSecretMultiDDHInput := by
  realize_ppt

private theorem computableInPolyTime_mddhPairs :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput =>
        p.2.2.2.pairs.map fun q =>
          (F.encode p.2.2.2.groupParameters q.1, F.encode p.2.2.2.groupParameters q.2))
      (encProd encUnary (encProd encUnary (encProd encUnary F.encSingleSecretMultiDDHInput)))
      (encList (encProd encBits encBits)) := by
  have hraw := F.encSingleSecretMultiDDHInput_pairs_polyTime F.computableInPolyTime_mddhStepInput
  exact hraw.of_enc_eq fun p =>
    (F.encList_encCarrierPair p.2.2.2.groupParameters p.2.2.2.pairs).symm

private theorem computableInPolyTime_mddhPairs_proj {f : List Bool × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput =>
        p.2.2.2.pairs.map fun q =>
          f (F.encode p.2.2.2.groupParameters q.1, F.encode p.2.2.2.groupParameters q.2))
      (encProd encUnary (encProd encUnary (encProd encUnary F.encSingleSecretMultiDDHInput)))
      (encList encBits) :=
  ((ComputableInPolyTime.map hf).comp F.computableInPolyTime_mddhPairs).of_enc_eq fun _ => by
    simp [List.map_map, Function.comp_def]

/-- `mddhHybridStepComp` is uniform strict PPT with unary `(rows, prefCols, suffCols)`. -/
theorem isPPTOn_mddhHybridStepComp :
    IsPPTOn
      (encProd encUnary (encProd encUnary (encProd encUnary F.encSingleSecretMultiDDHInput)))
      F.encMDDHInput F.mddhHybridStepComp := by
  let encIn := encProd encUnary
    (encProd encUnary (encProd encUnary F.encSingleSecretMultiDDHInput))
  let encRaw := encProd encUnary (encProd F.encDesc
    (encProd (encList encBits) (encList (encList encBits))))
  have hsec := F.encSingleSecretMultiDDHInput_secParam_polyTime F.computableInPolyTime_mddhStepInput
  have hgrp := F.encSingleSecretMultiDDHInput_groupParameters_polyTime
    F.computableInPolyTime_mddhStepInput
  have _ := F.isPPTOn_sampleExp hsec hgrp
  have _ := F.computableInPolyTime_mddhPairs_proj (ComputableInPolyTime.fst encBits encBits)
  have _ := F.computableInPolyTime_mddhPairs_proj (ComputableInPolyTime.snd encBits encBits)
  let encUCol : ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput → ProbComp (List (List Bool)) := fun p =>
    OracleComp.replicate p.1 (do
      let r ← F.sampleExp p.2.2.2.secParam p.2.2.2.groupParameters
      return F.smul (p.2.2.2.groupParameters, r, F.encode p.2.2.2.groupParameters
        (F.generator p.2.2.2.groupParameters)))
  have _ : IsPPTOn encIn (encList encBits) encUCol := by realize_ppt [encUCol]
  let encRCol : ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput → ProbComp (List (List Bool)) := fun p => do
    let s ← F.sampleExp p.2.2.2.secParam p.2.2.2.groupParameters
    return (p.2.2.2.pairs.map fun q => F.encode p.2.2.2.groupParameters q.1).map
      fun g => F.smul (p.2.2.2.groupParameters, s, g)
  have _ : IsPPTOn encIn (encList encBits) encRCol := by realize_ppt [encRCol]
  let sampRaw : ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput →
      ProbComp (ℕ × F.Desc × List (List Bool) × List (List (List Bool))) := fun p => do
    let pref ← OracleComp.replicate p.2.1 (encUCol p)
    let suff ← OracleComp.replicate p.2.2.1 (encRCol p)
    return (p.2.2.2.secParam, p.2.2.2.groupParameters,
      p.2.2.2.pairs.map fun q => F.encode p.2.2.2.groupParameters q.1,
      pref ++ (p.2.2.2.pairs.map fun q => F.encode p.2.2.2.groupParameters q.2) :: suff)
  have hsampRaw : IsPPTOn encIn encRaw sampRaw := by realize_ppt [sampRaw]
  refine isPPTOn_iff_encoded.mpr ((isPPTOn_iff_encoded.mp hsampRaw).congr fun p => ?_)
  have huEq : (List.map (F.encode p.2.2.2.groupParameters) <$>
      F.sampleUniformColComp p.1 p.2.2.2.secParam p.2.2.2.groupParameters) = encUCol p := by
    simp [sampleUniformColComp, encUCol, OracleComp.replicate_map, Function.comp_def, F.smul_encode]
  have hrEq : (List.map (F.encode p.2.2.2.groupParameters) <$>
      F.sampleRealColComp p.2.2.2.secParam p.2.2.2.groupParameters (p.2.2.2.pairs.map Prod.fst)) =
      encRCol p := by
    simp [sampleRealColComp, encRCol, List.map_map, Function.comp_def, F.smul_encode]
  simp only [sampRaw, mddhHybridStepComp, ← huEq, ← hrEq, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.map_bind, Function.comp_def, OracleComp.replicate_map, PMF.bind_map,
    PMF.pure_map, F.encMDDHInput_apply, encRaw, encProd_apply, F.encList_encodeEmbedding,
    F.encList_encList_encodeEmbedding, List.map_append, List.map_cons, List.map_map]
  rfl

private theorem mddhHybridStepComp_support_le {descLen rows cols : ℕ → ℕ} {κ step : ℕ}
    (hstep : step < cols κ) (L : PMF (ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput))
    (hL : ∀ q ∈ L.support, q.1 = rows κ ∧ q.2.1 = step ∧ q.2.2.1 = cols κ - step - 1 ∧
      q.2.2.2.secParam = κ ∧ (F.encDesc q.2.2.2.groupParameters).length ≤ descLen κ ∧
      q.2.2.2.pairs.length = rows κ) :
    ∀ q ∈ L.support, ∀ y ∈ (ProbComp.eval (F.mddhHybridStepComp q)).support,
      (F.encMDDHInput y).length ≤ F.mddhWordWidth descLen rows cols κ := by
  intro q hq y hy
  obtain ⟨hqr, hqs, hqsu, hκ, hd, hp⟩ := hL q hq
  supp_cases hy [mddhHybridStepComp] with ⟨pref, hpref, suff, hsuff, rfl⟩
  obtain ⟨hprefLen, hprefMem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hpref
  obtain ⟨hsuffLen, hsuffMem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hsuff
  have hle := F.length_encMDDHInput_le
    (descLen := descLen) (rows := rows) (cols := cols)
    ⟨q.2.2.2.secParam, q.2.2.2.groupParameters, q.2.2.2.pairs.map Prod.fst,
      pref ++ (q.2.2.2.pairs.map Prod.snd) :: suff⟩
    (hκ.symm ▸ hd) (by simp [hp, hκ])
    (by simp [hprefLen, hsuffLen, hqs, hqsu, hκ]; omega) fun col hcol => by
      rcases List.mem_append.mp hcol with hL' | hR'
      · simpa [hqr, hκ] using ((ProbComp.mem_support_replicate_iff _ _ _).mp (hprefMem col hL')).1
      · rcases List.mem_cons.mp hR' with rfl | hS
        · simp [hp, hκ]
        · have hs := hsuffMem col hS
          supp_cases hs [sampleRealColComp] with ⟨s', -, hs'⟩
          rw [hs']; simp [hp, hκ]
  simpa only [hκ] using hle

private theorem advantage_bind_sampleUniformColComp_le (rows n : ℕ) (d : F.Desc)
    (k : List (F.Carrier d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleUniformColComp rows n d)).bind k)
      ((F.mddhUniformColLaw d rows).bind k) ≤ (rows : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  have h1 : ∀ k' : F.Carrier d → Game,
      Game.advantage
        ((ProbComp.eval (do
          let r ← F.sampleExp n d
          return (r : ZMod (F.order d)) • F.generator d)).bind k')
        (((PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)).bind k') ≤
        1 / (2 : ℝ≥0) ^ n := fun k' => by
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_map, Function.comp_def] using
        F.advantage_bind_sampleExp_le n d fun s => k' (s • F.generator d)
  have hlaw : F.mddhUniformColLaw d rows =
      (PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)) rows).map
        List.ofFn := by
    unfold mddhUniformColLaw
    rw [Probability.PMF.iid_map, PMF.map_comp]
    rfl
  rw [hlaw, PMF.bind_map]
  refine (Game.advantage_replicate_iid_le rows _ _ h1 k).trans_eq ?_
  ring

private theorem advantage_bind_sampleRealColComp_le (n : ℕ) (d : F.Desc) {rows : ℕ}
    (a : Fin rows → ZMod (F.order d)) (k : List (F.Carrier d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleRealColComp n d (List.ofFn fun i => a i • F.generator d))).bind k)
      ((F.mddhRealColLaw d a).bind k) ≤ 1 / (2 : ℝ≥0) ^ n := by
  unfold sampleRealColComp mddhRealColLaw
  simp only [pmf_norm, List.map_ofFn, smul_smul]
  exact F.advantage_bind_sampleExp_le n d fun s => k (List.ofFn fun i => (s * a i) • F.generator d)

private theorem advantage_mddhHybridStepComp_le {rows cols κ step : ℕ}
    (d : F.Desc) (a : Fin rows → ZMod (F.order d))
    (u : F.Carrier d) (mid : Fin rows → F.Carrier d) (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval (F.mddhHybridStepComp
        (rows, step, cols - step - 1,
          ⟨κ, d, u, List.ofFn fun i => (a i • F.generator d, mid i)⟩))).bind
        fun out => k (F.encMDDHInput out))
      ((PMF.iid (F.mddhUniformColLaw d rows) step).bind fun pref =>
        (PMF.iid (F.mddhRealColLaw d a) (cols - step - 1)).bind fun suff =>
          k (F.encMDDHInput ⟨κ, d, List.ofFn (fun i => a i • F.generator d),
            List.ofFn pref ++ List.ofFn mid :: List.ofFn suff⟩)) ≤
      ((step * rows + (cols - step - 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  unfold mddhHybridStepComp
  simp only [List.map_ofFn, Function.comp_def, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  let Q := ProbComp.eval (OracleComp.replicate (cols - step - 1)
    (F.sampleRealColComp κ d (List.ofFn fun i => a i • F.generator d)))
  have h1 := Game.advantage_replicate_iid_le step
    (F.sampleUniformColComp rows κ d) (F.mddhUniformColLaw d rows)
    (F.advantage_bind_sampleUniformColComp_le rows κ d)
    (fun pref => Q.bind fun suff =>
      k (F.encMDDHInput ⟨κ, d, List.ofFn (fun i => a i • F.generator d),
        pref ++ List.ofFn mid :: suff⟩))
  have h2 := Game.advantage_bind_le_nnreal (PMF.iid (F.mddhUniformColLaw d rows) step) _ _
    fun pref => Game.advantage_replicate_iid_le (cols - step - 1)
      (F.sampleRealColComp κ d (List.ofFn fun i => a i • F.generator d))
      (F.mddhRealColLaw d a) (F.advantage_bind_sampleRealColComp_le κ d a)
      (fun suff => k (F.encMDDHInput ⟨κ, d, List.ofFn (fun i => a i • F.generator d),
        List.ofFn pref ++ List.ofFn mid :: suff⟩))
  refine (Game.advantage_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  push_cast
  ring

private theorem mddhHybridColsLaw_split_real (d : F.Desc) {rows cols step : ℕ}
    (hstep : step < cols) (a : Fin rows → ZMod (F.order d)) :
    F.mddhHybridColsLaw d rows cols step a =
      (F.mddhRealColLaw d a).bind fun mid =>
        (PMF.iid (F.mddhUniformColLaw d rows) step).bind fun pref =>
          (PMF.iid (F.mddhRealColLaw d a) (cols - step - 1)).map fun suff =>
            List.ofFn pref ++ mid :: List.ofFn suff := by
  have hsub : cols - step = (cols - step - 1) + 1 := by omega
  unfold mddhHybridColsLaw
  conv_lhs => rw [hsub]
  simp only [PMF.iid, PMF.monad_bind_eq_bind, PMF.map, Function.comp_def, List.ofFn_succ,
    PMF.bind_bind, PMF.pure_bind, Fin.cons_zero, Fin.cons_succ]
  rw [PMF.bind_comm]

private theorem mddhHybridColsLaw_split_random (d : F.Desc) {rows cols step : ℕ}
    (a : Fin rows → ZMod (F.order d)) :
    F.mddhHybridColsLaw d rows cols (step + 1) a =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) rows).bind fun u =>
        (PMF.iid (F.mddhUniformColLaw d rows) step).bind fun pref =>
          (PMF.iid (F.mddhRealColLaw d a) (cols - step - 1)).map fun suff =>
            List.ofFn pref ++ (List.ofFn fun i => u i • F.generator d) :: List.ofFn suff := by
  have hsub : cols - (step + 1) = cols - step - 1 := by omega
  unfold mddhHybridColsLaw
  rw [hsub]
  have h1 : (PMF.iid (F.mddhUniformColLaw d rows) (step + 1)).bind (fun pref =>
      (PMF.iid (F.mddhRealColLaw d a) (cols - step - 1)).map fun suff =>
        List.ofFn pref ++ List.ofFn suff) =
      ((PMF.iid (F.mddhUniformColLaw d rows) (step + 1)).map List.ofFn).bind fun pref =>
        (PMF.iid (F.mddhRealColLaw d a) (cols - step - 1)).map fun suff =>
          pref ++ List.ofFn suff := by rw [PMF.bind_map]; rfl
  rw [h1, pmf_iid_succ_map_ofFn_snoc, mddhUniformColLaw]
  simp only [pmf_norm, PMF.map, List.append_assoc, List.singleton_append]
  exact PMF.bind_comm _ _ _

private theorem multiDDHRandomTupleLaw_split (d : F.Desc) (r : ℕ) :
    F.multiDDHRandomTupleLaw d (Fin r) =
      (PMF.uniformOfFintype (Fin r → ZMod (F.order d))).bind fun a =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) r).map fun u i =>
          (a i • F.generator d, u i • F.generator d) := by
  unfold multiDDHRandomTupleLaw
  let e : ((Fin r → ZMod (F.order d)) × (Fin r → ZMod (F.order d))) ≃
      (Fin r → ZMod (F.order d) × ZMod (F.order d)) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Probability.PMF.iid_uniformOfFintype]
  relabel_uniform ← e

private noncomputable def mddhTaggedSingleLaw (setup : ℕ → PMF F.Desc) (rows cols : ℕ → ℕ)
    (κ step : ℕ)
    (tupleLaw : (d : F.Desc) → ZMod (F.order d) →
      PMF (Fin (rows κ) → F.Carrier d × F.Carrier d)) :
    PMF (ℕ × ℕ × ℕ × F.SingleSecretMultiDDHInput) :=
  (setup κ).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (tupleLaw d α).map fun tup =>
      (rows κ, step, cols κ - step - 1, ⟨κ, d, α • F.generator d, List.ofFn tup⟩)

private theorem mddhHybrid_hop_real {setup : ℕ → PMF F.Desc} {descLen rows cols : ℕ → ℕ}
    {κ step sizeBound : ℕ} (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (hstep : step < cols κ)
    (hRlen : ∀ bs ∈ ((F.mddhTaggedSingleLaw setup rows cols κ step
        (fun d α => F.multiDDHRealTupleLaw d _ α)).bind fun q =>
      (ProbComp.eval (F.mddhHybridStepComp q)).map F.encMDDHInput).support,
      bs.length ≤ F.mddhWordWidth descLen rows cols κ) :
    CircuitIndistinguishableAt (F.mddhWordWidth descLen rows cols κ) sizeBound
      (((step * rows κ + (cols κ - step - 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ)
      (F.mddhHybridWordEnsemble setup rows cols κ step)
      ((F.mddhTaggedSingleLaw setup rows cols κ step
          (fun d α => F.multiDDHRealTupleLaw d _ α)).bind fun q =>
        (ProbComp.eval (F.mddhHybridStepComp q)).map F.encMDDHInput) := by
  refine circuitIndistinguishableAt_of_forall_advantage_le
    (F.mddhHybridWordEnsemble_support_le hdesc hstep.le) hRlen fun f => ?_
  rw [Game.advantage_comm]
  simp only [mddhTaggedSingleLaw, multiDDHRealTupleLaw, mddhHybridWordEnsemble,
    F.mddhHybridColsLaw_split_real _ hstep, mddhRealColLaw, pmf_norm]
  have hswap (d : F.Desc) (k : ZMod (F.order d) → (Fin (rows κ) → ZMod (F.order d)) → PMF Bool) :
      ((PMF.uniformOfFintype _).bind fun α => (PMF.uniformOfFintype _).bind fun a => k α a) =
      (PMF.uniformOfFintype _).bind fun a => (PMF.uniformOfFintype _).bind fun α => k α a := by
    pmf_swap
  conv_lhs => arg 1; enter [2, d]; rw [hswap d]
  peel_binds
  exact F.advantage_mddhHybridStepComp_le (cols := cols κ) d a (α • F.generator d)
    (fun i => (α * a i) • F.generator d) (fun bs => PMF.pure (f bs))

private theorem mddhHybrid_hop_random {setup : ℕ → PMF F.Desc} {descLen rows cols : ℕ → ℕ}
    {κ step sizeBound : ℕ} (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    (hstep : step < cols κ)
    (hLlen : ∀ bs ∈ ((F.mddhTaggedSingleLaw setup rows cols κ step
        (fun d _ => F.multiDDHRandomTupleLaw d _)).bind fun q =>
      (ProbComp.eval (F.mddhHybridStepComp q)).map F.encMDDHInput).support,
      bs.length ≤ F.mddhWordWidth descLen rows cols κ) :
    CircuitIndistinguishableAt (F.mddhWordWidth descLen rows cols κ) sizeBound
      (((step * rows κ + (cols κ - step - 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ)
      ((F.mddhTaggedSingleLaw setup rows cols κ step
          (fun d _ => F.multiDDHRandomTupleLaw d _)).bind fun q =>
        (ProbComp.eval (F.mddhHybridStepComp q)).map F.encMDDHInput)
      (F.mddhHybridWordEnsemble setup rows cols κ (step + 1)) := by
  refine circuitIndistinguishableAt_of_forall_advantage_le
    hLlen (F.mddhHybridWordEnsemble_support_le hdesc hstep) fun f => ?_
  have hL :
      ((F.mddhTaggedSingleLaw setup rows cols κ step
          (fun d _ => F.multiDDHRandomTupleLaw d _)).bind fun q =>
        (ProbComp.eval (F.mddhHybridStepComp q)).map F.encMDDHInput).map f =
      (setup κ).bind fun d =>
        (PMF.uniformOfFintype (Fin (rows κ) → ZMod (F.order d))).bind fun a =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (rows κ)).bind fun u =>
            (ProbComp.eval (F.mddhHybridStepComp (rows κ, step, cols κ - step - 1,
              ⟨κ, d, 0, List.ofFn fun i => (a i • F.generator d, u i • F.generator d)⟩))).bind
              fun out => PMF.pure (f (F.encMDDHInput out)) := by
    simp only [mddhTaggedSingleLaw, F.multiDDHRandomTupleLaw_split, pmf_norm, PMF.map]
    congr 1; funext d
    drop_uniform with α
    simp only [mddhHybridStepComp]
  rw [hL]
  simp only [mddhHybridWordEnsemble, F.mddhHybridColsLaw_split_random, pmf_norm, PMF.map]
  peel_binds d a u
  exact F.advantage_mddhHybridStepComp_le (cols := cols κ) d a 0
    (fun i => u i • F.generator d) (fun bs => PMF.pure (f bs))

/-- **Concrete hybrid circuit reduction from single-secret Multi-DDH (`D₁`-MDDH) to `(rows, cols)`
`k = 1` Matrix-DDH**: uses `CircuitIndistinguishableAt.hybrid` over `cols κ` hops, yielding loss
`cols κ * (err + 2 * (cols κ * (rows κ + 1)) / 2 ^ κ)` with a single polynomial circuit-size
overhead depending only on `F` and no computability requirement on `rows` or `cols`. -/
theorem circuitIndistinguishableAt_mddh_of_singleSecretMultiDDH :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {setup : ℕ → PMF F.Desc} {descLen rows cols : ℕ → ℕ} {κ sizeBound : ℕ} {err : ℝ≥0},
        (∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ) →
        CircuitIndistinguishableAt (F.singleSecretMultiDDHWordWidth descLen rows κ)
          (sizeBound + p (2 * rows κ + 2 * cols κ + 1 +
            F.singleSecretMultiDDHWordWidth descLen rows κ +
            F.mddhWordWidth descLen rows cols κ)) err
          (F.singleSecretMultiDDHRealWordEnsemble setup rows κ)
          (F.singleSecretMultiDDHRandomWordEnsemble setup rows κ) →
        CircuitIndistinguishableAt (F.mddhWordWidth descLen rows cols κ) sizeBound
          ((cols κ : ℝ≥0) * (err +
            (2 * (cols κ * (rows κ + 1)) : ℝ≥0) / (2 : ℝ≥0) ^ κ))
          (F.mddhRealWordEnsemble setup rows cols κ)
          (F.mddhRandomWordEnsemble setup rows cols κ) := by
  obtain ⟨p₀, hp₀Poly, hp₀Mono, hp₀⟩ :=
    circuitIndistinguishableAt_bind_isPPTOn F.isPPTOn_mddhHybridStepComp
  refine ⟨fun n => p₀ n + 2, by fun_prop, fun a b hab => Nat.add_le_add_right (hp₀Mono hab) 2,
    fun {setup descLen rows cols κ sizeBound err} hdesc hind => ?_⟩
  set wSingle := F.singleSecretMultiDDHWordWidth descLen rows κ
  set wOut := F.mddhWordWidth descLen rows cols κ
  refine CircuitIndistinguishableAt.hybrid (F.mddhHybridWordEnsemble setup rows cols κ) (cols κ) _
    (F.mddhHybridWordEnsemble_support_le hdesc (Nat.zero_le _)) fun step hstep => ?_
  let singleReal :=
    F.mddhTaggedSingleLaw setup rows cols κ step (fun d α => F.multiDDHRealTupleLaw d _ α)
  let singleRand :=
    F.mddhTaggedSingleLaw setup rows cols κ step (fun d _ => F.multiDDHRandomTupleLaw d _)
  have hprefInd : CircuitIndistinguishableAt (2 * rows κ + 2 * cols κ + 1 + wSingle)
      (sizeBound + p₀ (2 * rows κ + 2 * cols κ + 1 + wSingle + wOut)) err
      (singleReal.map (encProd encUnary (encProd encUnary
        (encProd encUnary F.encSingleSecretMultiDDHInput))))
      (singleRand.map (encProd encUnary (encProd encUnary
        (encProd encUnary F.encSingleSecretMultiDDHInput)))) := by
    simpa only [singleReal, singleRand, mddhTaggedSingleLaw, encProd_apply, List.append_assoc,
      singleSecretMultiDDHRealWordEnsemble, singleSecretMultiDDHRandomWordEnsemble, pmf_norm] using
      circuitIndistinguishableAt_map_append
        (Cslib.Encoding.delimit (encUnary (rows κ)) ++
          Cslib.Encoding.delimit (encUnary step) ++
          Cslib.Encoding.delimit (encUnary (cols κ - step - 1)))
        (by enc_len) (hind.mono (by dsimp only; omega) le_rfl)
  have hsup (L : (d : F.Desc) → ZMod (F.order d) →
      PMF (Fin (rows κ) → F.Carrier d × F.Carrier d)) :
      ∀ q ∈ (F.mddhTaggedSingleLaw setup rows cols κ step L).support,
        q.1 = rows κ ∧ q.2.1 = step ∧ q.2.2.1 = cols κ - step - 1 ∧ q.2.2.2.secParam = κ ∧
          (F.encDesc q.2.2.2.groupParameters).length ≤ descLen κ ∧
          q.2.2.2.pairs.length = rows κ := by
    intro q hq
    supp_cases hq [mddhTaggedSingleLaw] with ⟨d, hd, α, tup, -, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, hdesc d hd, by simp⟩
  have hmid := hp₀
    (F.mddhHybridStepComp_support_le hstep singleReal (hsup _))
    (F.mddhHybridStepComp_support_le hstep singleRand (hsup _)) hprefInd
  refine (((F.mddhHybrid_hop_real (sizeBound := sizeBound) hdesc hstep hmid.1).trans hmid).trans
    (F.mddhHybrid_hop_random (sizeBound := sizeBound) hdesc hstep hmid.2.1)).mono le_rfl ?_
  have hle : step * rows κ + (cols κ - step - 1) ≤ cols κ * (rows κ + 1) := by
    have := Nat.mul_le_mul_right (rows κ) hstep.le
    have : cols κ * (rows κ + 1) = cols κ * rows κ + cols κ := by ring
    omega
  have hle' : ((step * rows κ + (cols κ - step - 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ ≤
      ((cols κ * (rows κ + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by gcongr
  refine (add_le_add (add_le_add hle' (le_refl err)) hle').trans_eq ?_
  rw [add_right_comm, add_comm _ err, ← add_div]; congr 2; push_cast; ring

/-- **Sub-exponential `(rows, cols)` `k = 1` Matrix-DDH from `SubExpDDH`**: combines the tight
single-secret Multi-DDH self-reduction with the `cols`-step hybrid in `Hybrid.lean` for any
polynomially bounded `rows` and `cols`. -/
theorem SubExpDDH.subExpMDDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {rows cols : ℕ → ℕ}
    (hDDH : F.SubExpDDH setup)
    (hrows : PolynomiallyBounded rows)
    (hcols : PolynomiallyBounded cols) :
    F.SubExpMDDH setup rows cols := by
  obtain ⟨wIn, hwInPoly, d, hsub, hinv⟩ := hDDH.exists_width_exp_and_expected_inv_order_le
  set wSingle := F.singleSecretMultiDDHWordWidth wIn rows
  set wOut := F.mddhWordWidth wIn rows cols
  have hwSinglePoly : PolynomiallyBounded wSingle :=
    F.polynomiallyBounded_singleSecretMultiDDHWordWidth hwInPoly hrows
  have hwOutPoly : PolynomiallyBounded wOut :=
    F.polynomiallyBounded_mddhWordWidth hwInPoly hrows hcols
  obtain ⟨p₁, hp₁Poly, -, hp₁⟩ := F.circuitIndistinguishableAt_singleSecretMultiDDH_of_ddh
  obtain ⟨p₂, hp₂Poly, -, hp₂⟩ := F.circuitIndistinguishableAt_mddh_of_singleSecretMultiDDH
  have hdesc (κ : ℕ) : ∀ desc ∈ (setup κ).support, (F.encDesc desc).length ≤ wIn κ :=
    fun desc hd => F.length_encDesc_le_of_ddhWidth (hsub.2.1 κ) hd
  let overhead (κ : ℕ) : ℕ :=
    p₂ (2 * rows κ + 2 * cols κ + 1 + wSingle κ + wOut κ) +
      p₁ (2 * rows κ + 1 + wIn κ + wSingle κ)
  let sampPoly (κ : ℕ) : ℕ :=
    cols κ * (4 * rows κ + 2 * (cols κ * (rows κ + 1)))
  refine ⟨wOut, hwOutPoly, d + 1, subExp_of_concrete_poly_reduction
    (overhead := overhead) (loss := cols) (invScale := fun κ => 2 * cols κ)
    (sampPoly := sampPoly) hsub
    (fun κ => F.mddhHybridWordEnsemble_support_le (hdesc κ) (Nat.zero_le _))
    (fun κ => F.mddhHybridWordEnsemble_support_le (hdesc κ) le_rfl)
    (by dsimp only [overhead]; fun_prop) hcols (by fun_prop)
    (by dsimp only [sampPoly]; fun_prop) ?_⟩
  filter_upwards [hinv] with κ hκInv sizeBound err hind
  have hsingle := hp₁ (count := rows) (sizeBound := sizeBound +
      p₂ (2 * rows κ + 2 * cols κ + 1 + wSingle κ + wOut κ))
    (hdesc κ) (hind.mono (by dsimp only [overhead, wSingle]; omega) le_rfl)
  refine (hp₂ (hdesc κ) hsingle).mono le_rfl ?_
  have h1 : (cols κ : ℝ≥0) * F.expectedInvOrder setup κ ≤
      ((2 * cols κ : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ := by
    calc
      (cols κ : ℝ≥0) * F.expectedInvOrder setup κ
        ≤ (cols κ : ℝ≥0) * (2 * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹) :=
          mul_le_mul_of_nonneg_left hκInv zero_le
      _ = ((2 * cols κ : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ := by push_cast; ring
  have h2 : (cols κ : ℝ≥0) * ((4 * rows κ : ℝ≥0) / (2 : ℝ≥0) ^ κ +
        (2 * (cols κ * (rows κ + 1)) : ℝ≥0) / (2 : ℝ≥0) ^ κ) =
      (sampPoly κ : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
    dsimp only [sampPoly]
    rw [← add_div, mul_div_assoc']
    congr 1; push_cast; ring
  calc
    (cols κ : ℝ≥0) * (err + F.expectedInvOrder setup κ +
        (4 * rows κ : ℝ≥0) / (2 : ℝ≥0) ^ κ +
        (2 * (cols κ * (rows κ + 1)) : ℝ≥0) / (2 : ℝ≥0) ^ κ)
      = (cols κ : ℝ≥0) * err +
          (cols κ : ℝ≥0) * F.expectedInvOrder setup κ +
          (cols κ : ℝ≥0) * ((4 * rows κ : ℝ≥0) / (2 : ℝ≥0) ^ κ +
            (2 * (cols κ * (rows κ + 1)) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by ring
    _ ≤ (cols κ : ℝ≥0) * err + ((2 * cols κ : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ +
          (sampPoly κ : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
      rw [h2]
      gcongr

end PrimeOrderGroupFamily

/-! ### `SubExpSXDH` specializations in both source groups `G₀` and `G₁` -/

namespace PairingGroupFamily.SubExpSXDH

variable {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}

/-- Tight single-secret Multi-DDH (`Q`-fold `D₁`-MDDH) in `P.G₀` from `P.SubExpSXDH setup`. -/
theorem subExpSingleSecretMultiDDH_left (h : P.SubExpSXDH setup) {count : ℕ → ℕ}
    (hcount : PolynomiallyBounded count) :
    P.G₀.SubExpSingleSecretMultiDDH setup count :=
  h.1.subExpSingleSecretMultiDDH hcount

/-- Tight single-secret Multi-DDH (`Q`-fold `D₁`-MDDH) in `P.G₁` from `P.SubExpSXDH setup`. -/
theorem subExpSingleSecretMultiDDH_right (h : P.SubExpSXDH setup) {count : ℕ → ℕ}
    (hcount : PolynomiallyBounded count) :
    P.G₁.toFamily.SubExpSingleSecretMultiDDH setup count :=
  h.2.subExpSingleSecretMultiDDH hcount

/-- Tight two-parameter `(n, m)` Multi-DDH (I) in `P.G₀` from `P.SubExpSXDH setup`. -/
theorem subExpMultiDDH_left (h : P.SubExpSXDH setup) {secretCount pairCount : ℕ → ℕ}
    (hsecret : PolynomiallyBounded secretCount)
    (hpair : PolynomiallyBounded pairCount) :
    P.G₀.SubExpMultiDDH setup secretCount pairCount :=
  h.1.subExpMultiDDH hsecret hpair

/-- Tight two-parameter `(n, m)` Multi-DDH (I) in `P.G₁` from `P.SubExpSXDH setup`. -/
theorem subExpMultiDDH_right (h : P.SubExpSXDH setup) {secretCount pairCount : ℕ → ℕ}
    (hsecret : PolynomiallyBounded secretCount)
    (hpair : PolynomiallyBounded pairCount) :
    P.G₁.toFamily.SubExpMultiDDH setup secretCount pairCount :=
  h.2.subExpMultiDDH hsecret hpair

/-- `(rows, cols)` `k = 1` Matrix-DDH in `P.G₀` from `P.SubExpSXDH setup`. -/
theorem subExpMDDH_left (h : P.SubExpSXDH setup) {rows cols : ℕ → ℕ}
    (hrows : PolynomiallyBounded rows)
    (hcols : PolynomiallyBounded cols) :
    P.G₀.SubExpMDDH setup rows cols :=
  h.1.subExpMDDH hrows hcols

/-- `(rows, cols)` `k = 1` Matrix-DDH in `P.G₁` from `P.SubExpSXDH setup`. -/
theorem subExpMDDH_right (h : P.SubExpSXDH setup) {rows cols : ℕ → ℕ}
    (hrows : PolynomiallyBounded rows)
    (hcols : PolynomiallyBounded cols) :
    P.G₁.toFamily.SubExpMDDH setup rows cols :=
  h.2.subExpMDDH hrows hcols

end PairingGroupFamily.SubExpSXDH

namespace SubExpSXDH

variable {S : PrimePairingSetup}

/-- Tight single-secret Multi-DDH (`Q`-fold `D₁`-MDDH) in `S.P.G₀` from `SubExpSXDH S`. -/
theorem subExpSingleSecretMultiDDH_left (h : SubExpSXDH S) {count : ℕ → ℕ}
    (hcount : PolynomiallyBounded count) :
    S.P.G₀.SubExpSingleSecretMultiDDH S.setupLaw count :=
  h.1.subExpSingleSecretMultiDDH hcount

/-- Tight single-secret Multi-DDH (`Q`-fold `D₁`-MDDH) in `S.P.G₁` from `SubExpSXDH S`. -/
theorem subExpSingleSecretMultiDDH_right (h : SubExpSXDH S) {count : ℕ → ℕ}
    (hcount : PolynomiallyBounded count) :
    S.P.G₁.toFamily.SubExpSingleSecretMultiDDH S.setupLaw count :=
  h.2.subExpSingleSecretMultiDDH hcount

/-- Tight two-parameter `(n, m)` Multi-DDH (I) in `S.P.G₀` from `SubExpSXDH S`. -/
theorem subExpMultiDDH_left (h : SubExpSXDH S) {secretCount pairCount : ℕ → ℕ}
    (hsecret : PolynomiallyBounded secretCount)
    (hpair : PolynomiallyBounded pairCount) :
    S.P.G₀.SubExpMultiDDH S.setupLaw secretCount pairCount :=
  h.1.subExpMultiDDH hsecret hpair

/-- Tight two-parameter `(n, m)` Multi-DDH (I) in `S.P.G₁` from `SubExpSXDH S`. -/
theorem subExpMultiDDH_right (h : SubExpSXDH S) {secretCount pairCount : ℕ → ℕ}
    (hsecret : PolynomiallyBounded secretCount)
    (hpair : PolynomiallyBounded pairCount) :
    S.P.G₁.toFamily.SubExpMultiDDH S.setupLaw secretCount pairCount :=
  h.2.subExpMultiDDH hsecret hpair

/-- `(rows, cols)` `k = 1` Matrix-DDH in `S.P.G₀` from `SubExpSXDH S`. -/
theorem subExpMDDH_left (h : SubExpSXDH S) {rows cols : ℕ → ℕ}
    (hrows : PolynomiallyBounded rows)
    (hcols : PolynomiallyBounded cols) :
    S.P.G₀.SubExpMDDH S.setupLaw rows cols :=
  h.1.subExpMDDH hrows hcols

/-- `(rows, cols)` `k = 1` Matrix-DDH in `S.P.G₁` from `SubExpSXDH S`. -/
theorem subExpMDDH_right (h : SubExpSXDH S) {rows cols : ℕ → ℕ}
    (hrows : PolynomiallyBounded rows)
    (hcols : PolynomiallyBounded cols) :
    S.P.G₁.toFamily.SubExpMDDH S.setupLaw rows cols :=
  h.2.subExpMDDH hrows hcols

end SubExpSXDH

end Cslib.Crypto
