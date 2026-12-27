/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BatchVerify.Security
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Order.Chebyshev

/-!
# Query Accounting, Finite-Control Reduction Steps, and Tightness Witnesses for Batch Verification

Provides query-budget accounting, intermediate existential-overhead (`IsPPTOn`-level)
finite-control discrete-logarithm reduction steps under `#5285`, and unconditional `0`-query
soundness tightness witnesses for the word-level Schnorr and shared-public-key BLS batch
verifiers in `CslibFrontier.Crypto.Computational.BatchVerify.Security` (which hosts the pointwise
concrete batch-to-single reductions `succProbability_batchSchnorrSmallGame_le`,
`succProbability_batchSchnorrGame_le`, and `succProbability_batchBLSGame_le`). It does not prove
explicit concrete-time or non-uniform reduction bounds: explicit `(tapes, states, time)` overheads
in `(k, |Control|, clockFn/cap, q, bound, pkLen)`, tying the `ControlProfile` `B` to those bounds,
and curried `F.encDiscreteLogInput` certificates for superpolynomial clocks remain open under
`#5285`.

* **Query-budget accounting:** `isQueryBounded_batchToSingleSchnorrForger` and
  `isQueryBounded_batchToSingleBLSForger` track `q ↦ q + bound` queries for any batch forger
  emitting at most `bound` entries.
* **Intermediate existential-overhead finite-control Schnorr batch → DiscreteLog steps (`#5285`):**
  `exists_batchSchnorrSmall_discreteLogStep_of_clockFn`,
  `exists_uniformBatchSchnorrSmall_discreteLogStep_of_computesOracleInTime`,
  `exists_batchSchnorr_discreteLogStep_of_clockFn`, and
  `exists_uniformBatchSchnorr_discreteLogStep_of_computesOracleInTime` compile a batch forger's
  `MultiTapePTM` (with unary polynomial-time computable step schedule `clockFn` / `cap`) together
  with `batchToSingleSchnorrForger` into a compiled inner forger `MultiTapePTM` `machine'` and
  invoke `SchnorrSignature.Concrete` (`schnorrConcreteForkingAdversary`, `schnorrConcreteError`).
* **Unconditional `0`-query sharpness & `Game.SuccWithin` refutations:**
  `batchSchnorrCancelPairForger` (a `2`-entry cancelling-key pair `[pk, -pk]` with canonical
  non-identity commitment `R = generator d` and scalar `z = 1`) and `batchBLSZeroSigForger`
  (a `2`-entry duplicate zero-signature pair) make `0` external queries and establish strictly
  positive concrete lower bounds `(2 ^ ℓ)⁻¹` (small-exponent Schnorr, `0 < ℓ`),
  `(F.order d - 1)⁻¹` (full-scalar Schnorr, via Cauchy-Schwarz on two i.i.d. draws of
  `sampleNonzeroExp`), and `(1 - 1 / 2 ^ n) * (P.G₀.order d)⁻¹` (shared-PK BLS, via the pointwise
  residue lower bound of `sampleNonzeroExp` and nonzero-digest probability `1 - (P.G₀.order d)⁻¹`),
  refuting any `Game.SuccWithin` claim strictly below those soundness floors over arbitrary
  admitting resource predicates.

## Main definitions

* `Cslib.Crypto.batchSchnorrCancelPairForger`: `0`-query `2`-entry cancelling-key Schnorr batch
  forger with canonical non-identity commitment `generator d` and scalar `1`.
* `Cslib.Crypto.batchBLSZeroSigForger`: `0`-query `2`-entry zero-signature shared-PK BLS batch
  forger.

## Main results

* `Cslib.Crypto.isQueryBounded_batchToSingleSchnorrForger`,
  `Cslib.Crypto.isQueryBounded_batchToSingleBLSForger`: explicit `q + bound` query accounting.
* `exists_batchSchnorrSmall_discreteLogStep_of_clockFn`,
  `exists_uniformBatchSchnorrSmall_discreteLogStep_of_computesOracleInTime`,
  `exists_batchSchnorr_discreteLogStep_of_clockFn`,
  `exists_uniformBatchSchnorr_discreteLogStep_of_computesOracleInTime`
  (in `DecodablePrimeOrderGroupFamily`): intermediate existential-overhead (`IsPPTOn`-level)
  finite-control reduction steps to `PrimeOrderGroupFamily.discreteLogGame` under `#5285` (not
  explicit concrete-time or non-uniform reductions).
* `DecodablePrimeOrderGroupFamily.inv_pow_le_succProbability_batchSchnorrSmallGame_cancelPair`,
  `DecodablePrimeOrderGroupFamily.not_batchSchnorrSmall_succWithin_of_lt`,
  `DecodablePrimeOrderGroupFamily.inv_order_sub_le_succProbability_batchSchnorrGame_cancelPair`,
  `DecodablePrimeOrderGroupFamily.not_batchSchnorr_succWithin_of_lt`,
  `BiDecodablePairingGroupFamily.inv_order_sub_le_succProbability_batchBLSGame_zeroSig`,
  `BiDecodablePairingGroupFamily.not_batchBLS_succWithin_of_lt`: unconditional
  `0`-query soundness lower bounds and `Game.SuccWithin` refutations.

## Scope

* Finite-control reduction steps (`ComputesOracleInTime`, `MultiTapePTM.runOracle`) inherit the
  resource-model note from `CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete` and
  `CslibFrontier.Crypto.Game.Concrete` (`#5285`). In
  `exists_batchSchnorrSmall_discreteLogStep_of_clockFn` and
  `exists_batchSchnorr_discreteLogStep_of_clockFn`, the existentials
  `(k', Control', machine', tapes, states, C_d, D_d, c₁, d₁)` quantify after
  `(F, machine, clockFn, width)`: `clockFn` is absorbed into `(machine', c₁, d₁)` via
  `exists_computesOracleInTime_of_clockFn`, so `clock' := c₁ * (n + pkLen + 1) ^ d₁` is only the
  inner compiled forger `machine'` clock (`clockFn n` does not appear explicitly in this formula
  because its dependence is absorbed into `(c₁, d₁)`), while `dlAdv`'s certified
  `ComputesInControlTimeOn` bound on the uncurried input `F.encSchnorrConcreteForkInput` is
  `C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^ D_d`
  (instantiated at `clock0 = clock'`, `queryBound0 = q + bound`, `pkLen0 = pkLen`, raising
  `clock'` to unknown `D_d` and not directly discharging `F.WithinDiscreteLogControl`). In
  `exists_uniformBatchSchnorrSmall_discreteLogStep_of_computesOracleInTime` and
  `exists_uniformBatchSchnorr_discreteLogStep_of_computesOracleInTime`, the existentials
  `(k', Control', machine', tapes, states, C_d, D_d, c₁, d₁, B)` additionally quantify after
  `(description, width, cap, q, bound, pkLen, t, adv)` (plus `weightBits` in the small-exponent
  theorem), absorbing `cap` into `(c₁, d₁)`, and the existential `ControlProfile` `B` (from
  `exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary`) is untied to
  `(tapes, states, C_d, D_d, c₁, d₁)` or to `(cap, q, bound, pkLen)`, so concrete
  `Game.SuccWithin` bounds for `F.discreteLogGame` do not transfer quantitatively until `#5285`
  lands. All four steps require unary polynomial-time computable schedules
  (`ComputableInPolyTime _ encUnary encUnary`), excluding superpolynomial schedules and
  non-uniform circuit families.
* Query-budget accounting and `0`-query soundness lower bounds / `Game.SuccWithin` refutations are
  unconditional. Pointwise concrete batch-to-single reductions (`succProbability_batch*_le`) and
  asymptotic `Negligible` EUF-CMA theorems live in
  `CslibFrontier.Crypto.Computational.BatchVerify.Security`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
  (BLS and Schnorr).
* M. Bellare, J. A. Garay, and T. Rabin, *Fast Batch Verification for Modular Exponentiation and
  Digital Signatures*, EUROCRYPT 1998 (background motivation).
-/

public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Shared decoders, query accounting, and machine compilation -/

section SharedHelpers

private def decWordSchnorrBatchEntry : Decoder encWordSchnorrBatchEntry :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun e => (e.pk, e.msg, e.sig))
    (fun _ => rfl) (fun _ => rfl)

private theorem isQueryBounded_bind_of_runWith_length_le {Entry α : Type}
    {p : FunctionOracleComp Bool (List Entry)} {k : List Entry → FunctionOracleComp Bool α}
    {q bound : ℕ}
    (hp : p.IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List Entry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle p s).support → entries.length ≤ bound)
    (hk : ∀ entries : List Entry, (k entries).IsQueryBounded entries.length) :
    (p >>= k).IsQueryBounded (q + bound) := by
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le
    fun TState toracle ts ts' res tr hmem => ?_
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨entries, ts₁, tr₁⟩, h1, h2⟩ := hmem
  change (res, ts', tr) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript toracle) (k entries)
    (ts₁, tr₁)).support at h2
  rw [ProbOracleComp.run_interpret_withTranscript_append, PMF.mem_support_map_iff] at h2
  obtain ⟨⟨res', ts₂, tr₂⟩, h2', hEq⟩ := h2
  rcases Prod.mk.inj hEq with ⟨_, hst⟩
  rcases Prod.mk.inj hst with ⟨_, htr⟩
  have hlenE : entries.length ≤ bound :=
    hlen (TState × _) (OracleComp.withTranscript toracle) (ts, []) (ts₁, tr₁) entries h1
  have htr1 : tr₁.length ≤ q := hp.length_transcript_le toracle h1
  have htr2 : tr₂.length ≤ entries.length := (hk entries).length_transcript_le toracle h2'
  rw [← htr, List.length_append]
  omega

private theorem isQueryBounded_queryPick {Entry : Type} (default : Entry)
    (msg sig key : Entry → List Bool) (entries : List Entry) :
    (do
      let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, key e)
      let idxOpt ← ProbOracleComp.sample (Cslib.ProbComp.sampleUniformInterval entries.length 1)
      let chosen := entries.getD (idxOpt.getD 0) default
      return (msg chosen, sig chosen) :
      FunctionOracleComp Bool (List Bool × List Bool)).IsQueryBounded entries.length := by
  have hmap : (entries.mapM fun e =>
      List.take 0 <$> ProbOracleComp.query
        (spec := fun _ : Bool × List Bool => List Bool) (true, key e)).IsQueryBounded
      entries.length := by
    induction entries with
    | nil => exact .pure [] 0
    | cons e es ih =>
      rw [List.mapM_cons]
      have h1 : (List.take 0 <$> ProbOracleComp.query
          (spec := fun _ : Bool × List Bool => List Bool) (true, key e)).IsQueryBounded 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      exact (h1.bind fun _ => ih.bind fun _ => .pure _ 0).mono (by
        simp only [List.length_cons]
        omega)
  exact hmap.bind fun _ => (ProbOracleComp.IsQueryBounded.sample _).bind fun _ => .pure _ 0

/-- `batchToSingleSchnorrForger` adds at most `bound` external random-oracle queries whenever
every supported run of `forger n pk` outputs at most `bound` batch entries. -/
theorem isQueryBounded_batchToSingleSchnorrForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry))
    {n : ℕ} {pk : List Bool} {q bound : ℕ}
    (hq : (forger n pk).IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (forger n pk) s).support →
        entries.length ≤ bound) :
    (batchToSingleSchnorrForger forger n pk).IsQueryBounded (q + bound) :=
  isQueryBounded_bind_of_runWith_length_le hq hlen
    (isQueryBounded_queryPick ⟨[], [], []⟩ WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig
      WordSchnorrBatchEntry.hashKey)

/-- `batchToSingleBLSForger` adds at most `bound` external random-oracle queries whenever every
supported run of `forger n pk` outputs at most `bound` batch entries. -/
theorem isQueryBounded_batchToSingleBLSForger
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry))
    {n : ℕ} {pk : List Bool} {q bound : ℕ}
    (hq : (forger n pk).IsQueryBounded q)
    (hlen : ∀ (State : Type) (oracle : Bool × List Bool → StateT State PMF (List Bool))
      (s s' : State) (entries : List WordBLSBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (forger n pk) s).support →
        entries.length ≤ bound) :
    (batchToSingleBLSForger forger n pk).IsQueryBounded (q + bound) :=
  isQueryBounded_bind_of_runWith_length_le hq hlen
    (isQueryBounded_queryPick ⟨[], []⟩ WordBLSBatchEntry.msg WordBLSBatchEntry.sig
      WordBLSBatchEntry.msg)

private theorem exists_computesOracleInTime_of_clockFn {Entry : Type}
    (encEntry : Entry ↪ List Bool) (decEntry : Decoder encEntry) (default : Entry)
    (msg sig key : Entry → List Bool)
    (hmsg : ComputableInPolyTime msg encEntry encBits)
    (hsig : ComputableInPolyTime sig encEntry encBits)
    (hkey : ComputableInPolyTime key encEntry encBits)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {clockFn : ℕ → ℕ} (hclock : ComputableInPolyTime clockFn encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (c d : ℕ),
      ∀ (n pkLen : ℕ) (adv : List Bool → FunctionOracleComp Bool (List Entry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle
            ((encProd encBits encBits) <$> (do
              let entries ← adv pk
              let _ ← entries.mapM fun e => List.take 0 <$> ProbOracleComp.query (true, key e)
              let idxOpt ← ProbOracleComp.sample
                (Cslib.ProbComp.sampleUniformInterval entries.length 1)
              let chosen := entries.getD (idxOpt.getD 0) default
              return (msg chosen, sig chosen))) s =
            ProbOracleComp.runWith oracle
              (machine'.runOracle (c * (n + pkLen + 1) ^ d)
                (encProd encUnary encBits (n, pk))) s := by
  let clk : List Bool → ℕ := fun w => clockFn ((Decoder.unary.pair Decoder.bits).decode w).1
  have _ := (Decoder.unary.pair Decoder.bits).computableInPolyTime
  have hclk : ComputableInPolyTime clk encBits encUnary := hclock.comp (by realize_ppt)
  have hr1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        machine.runOracle (clockFn p.1) (encProd encUnary encBits p)) :=
    ((IsOraclePPTOn.runOracle_of_clock machine hclk).preprocess
      (ComputableInPolyTime.of_eq (encIn := encProd encUnary encBits) (encOut := encBits)
        fun _ => rfl)).congr fun p _ _ _ => by
          dsimp only [clk]
          rw [show delimit (encUnary p.1) ++ encBits p.2 = encProd encUnary encBits p from rfl,
            (Decoder.unary.pair Decoder.bits).decode_enc]
  have hqp : IsOraclePPTOn encBits (encProd encBits encBits)
      (fun raw => queryAndPickEntry default msg sig key ((Decoder.list decEntry).decode raw)) :=
    (isOraclePPTOn_queryAndPickEntry encEntry default msg sig key hmsg hsig hkey).preprocess
      (Decoder.list decEntry).computableInPolyTime
  have hbind : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        machine.runOracle (clockFn p.1) (encProd encUnary encBits p) >>= fun raw =>
          queryAndPickEntry default msg sig key ((Decoder.list decEntry).decode raw)) :=
    hr1.bind hqp
  obtain ⟨t, ht, _, k', Control', hfin, m', hm'⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hbind
  obtain ⟨c0, d, htle⟩ := ht.exists_le
  refine ⟨k', Control', hfin, m', c0 * 2 ^ d, d, fun n pkLen adv hadv pk hpk State oracle s => ?_⟩
  obtain ⟨hlaw_m, hhalt_m⟩ := hm' (n, pk) State oracle s
  refine Eq.trans ?_ (hlaw_m.trans ?_)
  · have hmap :
        (ProbOracleComp.runWith oracle (adv pk) s).map (Prod.map (encList encEntry) id) =
        ProbOracleComp.runWith oracle
          (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s := by
      simpa [ProbOracleComp.runWith_map] using hadv pk hpk State oracle s
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_bind, ← hmap, PMF.bind_map]
    refine congrArg (PMF.map (Prod.map (encProd encBits encBits) id))
      (PMF.bind_congr_on_support _ _ _ fun _ _ => ?_)
    simp [queryAndPickEntry, (Decoder.list decEntry).decode_enc]
  · have hlen_in : (encProd encUnary encBits (n, pk)).length + 1 ≤ 2 * (n + pkLen + 1) := by
      enc_len
    have hle_step : t (n, pk) ≤ c0 * 2 ^ d * (n + pkLen + 1) ^ d :=
      (htle (n, pk)).trans ((Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left hlen_in d)).trans_eq
        (by rw [Nat.mul_pow, ← Nat.mul_assoc]))
    rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_map,
      run_interpret_runOracleConfigFrom_eq_of_halted m' oracle _ hle_step s hhalt_m]

end SharedHelpers

/-! ### 1. Intermediate finite-control Schnorr batch → DiscreteLog steps (`#5285`) -/

namespace DecodablePrimeOrderGroupFamily

private theorem exists_batchToSingleSchnorr_discreteLog_of_clockFn
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ),
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encSchnorrConcreteForkInput encBits
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      ∀ (n q bound pkLen : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n d (width n))
            (batchToSingleSchnorrForger (fun _ => adv) n)) ≤
          PrimeOrderGroupFamily.schnorrConcreteError (q + bound) n (width n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) := by
  obtain ⟨k', Control', hfin', m', c₁, d₁, hm'⟩ := exists_computesOracleInTime_of_clockFn
    encWordSchnorrBatchEntry decWordSchnorrBatchEntry ⟨[], [], []⟩
    WordSchnorrBatchEntry.msg WordSchnorrBatchEntry.sig WordSchnorrBatchEntry.hashKey
    (by realize_ppt) (by realize_ppt) (by realize_ppt [WordSchnorrBatchEntry.hashKey])
    machine hclockFn
  obtain ⟨tapes, states, C_d, D_d, htime⟩ :=
    F.toPrimeOrderGroupFamily.exists_computesInControlTimeOn_schnorrConcreteForkingAdversary
      m' hwidth
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime,
    F.toPrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary_uncurried m' hwidth,
    fun n q bound pkLen d hm hpk adv hq hadv hbound => ?_⟩
  let clock' := c₁ * (n + pkLen + 1) ^ d₁
  exact F.toPrimeOrderGroupFamily.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le
    m' width n clock' (q + bound) pkLen d hm hpk
    (batchToSingleSchnorrForger (fun _ => adv) n)
    (fun pk hpk_len => isQueryBounded_batchToSingleSchnorrForger (fun _ => adv)
      (hq pk hpk_len) (fun State oracle s s' entries hmem =>
        hbound pk hpk_len State oracle s s' entries hmem))
    (fun pk hpk_len State oracle s => by
      simpa [batchToSingleSchnorrForger] using
        hm' n pkLen adv hadv pk hpk_len State oracle s)

private theorem schnorrKeyGen_length_le_and_logged_bound
    (F : DecodablePrimeOrderGroupFamily) {n m bound pkLen : ℕ} {d : F.Desc}
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen)
    {adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hbound : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
        entries.length ≤ bound)
    {keys : List Bool × List Bool} (hk : keys ∈ (ProbComp.eval (F.nonzeroSigKeyGen n d)).support)
    {entries : List WordSchnorrBatchEntry}
    {st : List (List Bool × List Bool) × List (List Bool × BitString m)}
    (hmem : (entries, st) ∈ (ProbOracleComp.runWith
      (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
      (adv keys.1) ([], [])).support) :
    entries.length ≤ bound := by
  obtain ⟨α, _, hpkEq, _⟩ := F.mem_support_eval_nonzeroSigKeyGen n d hk
  exact hbound _ (hpkEq ▸ hpk (α • F.generator d)) _ _ _ _ _ hmem

/-- **Intermediate existential-overhead (`IsPPTOn`-level) finite-control reduction step for
small-exponent Schnorr batch verification from a unary polynomial-time clock schedule under
`#5285`** (not an explicit concrete-time or non-uniform reduction; explicit `(tapes, states, time)`
overheads in `(k, |Control|, clockFn, q, bound, pkLen)` and curried `F.encDiscreteLogInput`
certificates for superpolynomial clocks remain open under `#5285`). Quantifying
`(k', Control', machine', tapes, states, C_d, D_d, c₁, d₁)` after `(F, machine, clockFn, width)`,
compiles `machine` (with `clockFn` absorbed into `(machine', c₁, d₁)`) together with
`batchToSingleSchnorrForger` into one fixed inner forger `MultiTapePTM` `machine'` running in
inner clock `clock' := c₁ * (n + pkLen + 1) ^ d₁` (`clockFn n` does not appear explicitly in this
formula because its dependence is absorbed into `(c₁, d₁)`), and certifies
`schnorrConcreteForkingAdversary machine' width` on the uncurried input
`F.encSchnorrConcreteForkInput` in
`C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^ D_d` steps
(instantiated at `clock0 = clock'`, `queryBound0 = q + bound`, `pkLen0 = pkLen`, raising `clock'`
to unknown `D_d`; this uncurried certificate does not directly discharge
`F.WithinDiscreteLogControl`). Paired with the advantage bound
`(2 * bound) * schnorrConcreteError (q + bound) n (width n) ε_DL +`
`((F.order d - 1)⁻¹ + (2 ^ ℓ)⁻¹ + ((F.order d)⁻¹ + 2 / 2 ^ n))`. -/
theorem exists_batchSchnorrSmall_discreteLogStep_of_clockFn
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ),
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encSchnorrConcreteForkInput encBits
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      ∀ (n q bound pkLen ℓ : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        Game.succProbability (F.batchSchnorrSmallGame n d (width n) ℓ adv) ≤
          ((2 * bound : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q + bound) n (width n)
            (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) +
            (((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + (2 ^ ℓ : ℝ≥0)⁻¹ +
              ((F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n)) := by
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, hppt, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hclockFn hwidth
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, hppt,
    fun n q bound pkLen ℓ d hm hpk adv hq hadv hbound => ?_⟩
  have hsingle := hcore n q bound pkLen d hm hpk adv hq hadv hbound
  have hbatch := F.succProbability_batchSchnorrSmallGame_le n d (width n) ℓ bound adv
    fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound hpk hbound hk hmem
  exact hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)

private theorem exists_batchToSingleSchnorr_uniform_discreteLog
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary)
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (hpkLenPoly : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ)
        (B : ControlTime.ControlProfile),
      let clock' : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
      let dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          F.schnorrConcreteForkingAdversary machine' width (clock' n) (q n + bound n) (pkLen n) n
            input
      PolynomiallyBounded B.profile ∧
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      (∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n))
            (batchToSingleSchnorrForger (fun _ => adv n) n)) ≤
          PrimeOrderGroupFamily.schnorrConcreteError (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, -, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hcap hwidth
  have hclock' : ComputableInPolyTime (fun n => c₁ * (n + pkLen n + 1) ^ d₁) encUnary encUnary := by
    fun_prop
  have hqb : ComputableInPolyTime (fun n => q n + bound n) encUnary encUnary := by fun_prop
  obtain ⟨B, hBpoly, hBwithin⟩ :=
    F.toPrimeOrderGroupFamily.exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary
      m' hwidth hclock' hqb hpkLenPoly
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B, hBpoly, htime,
    F.toPrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary m' hwidth hclock' hqb
      hpkLenPoly, hBwithin, fun n => ?_⟩
  have hadv_n : ∀ pk : List Bool, pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv n pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle (cap n) (encProd encUnary encBits (n, pk))) s := by
    intro pk hpk_len State oracle s
    obtain ⟨hlaw, hhalt⟩ := hmach (n, pk) State oracle s
    rw [hlaw, MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _
        (hcap_le n pk.length hpk_len) s hhalt]
  exact hcore n (q n) (bound n) (pkLen n) (description n) (hwq n) (hpk n) (adv n) (hq n) hadv_n
    (hbound n)

/-- **Intermediate existential-overhead (`IsPPTOn`-level) schedule-uniform finite-control reduction
step for small-exponent Schnorr batch verification from `ComputesOracleInTime` under `#5285`**
(not an explicit concrete-time reduction; explicit overhead bounds tying `B` to
`(k, |Control|, cap, q, bound, pkLen)` and superpolynomial-clock `F.encDiscreteLogInput`
certificates remain open under `#5285`). When `(width, cap, q, bound, pkLen)` are unary
polynomial-time computable in `n` (excluding superpolynomial schedules), quantifies
`(k', Control', machine', tapes, states, C_d, D_d, c₁, d₁, B)` after
`(F, description, width, cap, q, bound, pkLen, weightBits, t, adv)`, absorbing `cap` into
`(c₁, d₁)` for the inner compiled forger `machine'` clock `clock' n := c₁ * (n + pkLen n + 1) ^ d₁`.
The existential polynomially bounded `ControlProfile` `B` is untied to
`(tapes, states, C_d, D_d, c₁, d₁)` or to `(cap, q, bound, pkLen)`, so concrete `Game.SuccWithin`
bounds for `F.discreteLogGame` do not transfer quantitatively; `dlAdv` is certified `IsPPTOn` (on
`F.encDiscreteLogInput`) and `WithinDiscreteLogControl n B` across all `n`. -/
theorem exists_uniformBatchSchnorrSmall_discreteLogStep_of_computesOracleInTime
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen weightBits : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary)
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (hpkLenPoly : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ)
        (B : ControlTime.ControlProfile),
      let clock' : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
      let dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          F.schnorrConcreteForkingAdversary machine' width (clock' n) (q n + bound n) (pkLen n) n
            input
      PolynomiallyBounded B.profile ∧
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      (∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability
            (F.batchSchnorrSmallGame n (description n) (width n) (weightBits n) (adv n)) ≤
          ((2 * bound n : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n)) +
            (((F.order (description n) - 1 : ℕ) : ℝ≥0)⁻¹ + (2 ^ weightBits n : ℝ≥0)⁻¹ +
              ((F.order (description n) : ℝ≥0)⁻¹ + 2 / 2 ^ n)) := by
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B,
      hBpoly, htime, hppt, hBwithin, hcore⟩ :=
    F.exists_batchToSingleSchnorr_uniform_discreteLog hwidth hcap hqPoly hboundPoly hpkLenPoly
      hwq hpk hcomp hcap_le hq hbound
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B,
    hBpoly, htime, hppt, hBwithin, fun n => ?_⟩
  have hsingle := hcore n
  have hbatch := F.succProbability_batchSchnorrSmallGame_le n (description n) (width n)
    (weightBits n) (bound n) (adv n) fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound (hpk n) (hbound n) hk hmem
  exact hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)

/-- **Intermediate existential-overhead (`IsPPTOn`-level) finite-control reduction step for
full-scalar Schnorr batch verification from a unary polynomial-time clock schedule under `#5285`**
(not an explicit concrete-time or non-uniform reduction; explicit `(tapes, states, time)` overheads
in `(k, |Control|, clockFn, q, bound, pkLen)` and curried `F.encDiscreteLogInput` certificates for
superpolynomial clocks remain open under `#5285`). Quantifying
`(k', Control', machine', tapes, states, C_d, D_d, c₁, d₁)` after `(F, machine, clockFn, width)`,
compiles `machine` (with `clockFn` absorbed into `(machine', c₁, d₁)`) together with
`batchToSingleSchnorrForger` into one fixed inner forger `MultiTapePTM` `machine'` running in
inner clock `clock' := c₁ * (n + pkLen + 1) ^ d₁` (`clockFn n` does not appear explicitly in this
formula because its dependence is absorbed into `(c₁, d₁)`), and certifies
`schnorrConcreteForkingAdversary machine' width` on the uncurried input
`F.encSchnorrConcreteForkInput` in
`C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^ D_d` steps
(instantiated at `clock0 = clock'`, `queryBound0 = q + bound`, `pkLen0 = pkLen`, raising `clock'`
to unknown `D_d`; this uncurried certificate does not directly discharge
`F.WithinDiscreteLogControl`). Paired with the advantage bound
`(2 * bound) * schnorrConcreteError (q + bound) n (width n) ε_DL +`
`((F.order d - 1)⁻¹ + bound / 2 ^ n + ((F.order d)⁻¹ + 2 / 2 ^ n))`. -/
theorem exists_batchSchnorr_discreteLogStep_of_clockFn
    (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) {clockFn : ℕ → ℕ}
    (hclockFn : ComputableInPolyTime clockFn encUnary encUnary)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ),
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encSchnorrConcreteForkInput encBits
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      ∀ (n q bound pkLen : ℕ) (d : F.Desc), 2 ^ width n ≤ F.order d →
        (∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) →
        ∀ (adv : List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)),
        (∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
          ProbOracleComp.runWith oracle ((encList encWordSchnorrBatchEntry) <$> adv pk) s =
            ProbOracleComp.runWith oracle
              (machine.runOracle (clockFn n) (encProd encUnary encBits (n, pk))) s) →
        (∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
          (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
          (entries : List WordSchnorrBatchEntry),
          (entries, s') ∈ (ProbOracleComp.runWith oracle (adv pk) s).support →
            entries.length ≤ bound) →
        let clock' := c₁ * (n + pkLen + 1) ^ d₁
        let dlAdv := F.schnorrConcreteForkingAdversary machine' width clock' (q + bound) pkLen
        Game.succProbability (F.batchSchnorrGame n d (width n) adv) ≤
          ((2 * bound : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q + bound) n (width n)
            (Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d) dlAdv n)) +
            (((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0) +
              ((F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n)) := by
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, hppt, hcore⟩ :=
    F.exists_batchToSingleSchnorr_discreteLog_of_clockFn machine hclockFn hwidth
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, htime, hppt,
    fun n q bound pkLen d hm hpk adv hq hadv hbound => ?_⟩
  have hsingle := hcore n q bound pkLen d hm hpk adv hq hadv hbound
  have hbatch := F.succProbability_batchSchnorrGame_le n d (width n) bound adv
    fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound hpk hbound hk hmem
  exact hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)

/-- **Intermediate existential-overhead (`IsPPTOn`-level) schedule-uniform finite-control reduction
step for full-scalar Schnorr batch verification from `ComputesOracleInTime` under `#5285`** (not an
explicit concrete-time reduction; explicit overhead bounds tying `B` to
`(k, |Control|, cap, q, bound, pkLen)` and superpolynomial-clock `F.encDiscreteLogInput`
certificates remain open under `#5285`). When `(width, cap, q, bound, pkLen)` are unary
polynomial-time computable in `n` (excluding superpolynomial schedules), quantifies
`(k', Control', machine', tapes, states, C_d, D_d, c₁, d₁, B)` after
`(F, description, width, cap, q, bound, pkLen, t, adv)`, absorbing `cap` into `(c₁, d₁)` for the
inner compiled forger `machine'` clock `clock' n := c₁ * (n + pkLen n + 1) ^ d₁`. The existential
polynomially bounded `ControlProfile` `B` is untied to `(tapes, states, C_d, D_d, c₁, d₁)` or to
`(cap, q, bound, pkLen)`, so concrete `Game.SuccWithin` bounds for `F.discreteLogGame` do not
transfer quantitatively; `dlAdv` is certified `IsPPTOn` (on `F.encDiscreteLogInput`) and
`WithinDiscreteLogControl n B` across all `n`. -/
theorem exists_uniformBatchSchnorr_discreteLogStep_of_computesOracleInTime
    (F : DecodablePrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width cap q bound pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary)
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary)
    (hpkLenPoly : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ}
    {adv : ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)}
    (hcomp : ComputesOracleInTime (encList encWordSchnorrBatchEntry) t adv)
    (hcap_le : ∀ n m, m ≤ pkLen n → t n m ≤ cap n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n))
    (hbound : ∀ n (pk : List Bool), pk.length ≤ pkLen n → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (entries : List WordSchnorrBatchEntry),
      (entries, s') ∈ (ProbOracleComp.runWith oracle (adv n pk) s).support →
        entries.length ≤ bound n) :
    ∃ (k' : ℕ) (Control' : Type) (_ : Finite Control')
        (machine' : MultiTapePTM k' Bool Control' Bool) (tapes states C_d D_d c₁ d₁ : ℕ)
        (B : ControlTime.ControlProfile),
      let clock' : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
      let dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          F.schnorrConcreteForkingAdversary machine' width (clock' n) (q n + bound n) (pkLen n) n
            input
      PolynomiallyBounded B.profile ∧
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          C_d * (n' + (F.encDesc d').length + pk'.length + clock0 + queryBound0 + pkLen0 + 1) ^
            D_d)
        (fun ((clock0, queryBound0, pkLen0), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine' width clock0 queryBound0 pkLen0 n' (d', pk')) ∧
      IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      (∀ n : ℕ, F.toPrimeOrderGroupFamily.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability (F.batchSchnorrGame n (description n) (width n) (adv n)) ≤
          ((2 * bound n : ℕ) : ℝ≥0) * PrimeOrderGroupFamily.schnorrConcreteError
              (q n + bound n) n (width n)
            (Game.succProbability
              (F.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n)) +
            (((F.order (description n) - 1 : ℕ) : ℝ≥0)⁻¹ + (bound n : ℝ≥0) / (2 ^ n : ℝ≥0) +
              ((F.order (description n) : ℝ≥0)⁻¹ + 2 / 2 ^ n)) := by
  obtain ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B,
      hBpoly, htime, hppt, hBwithin, hcore⟩ :=
    F.exists_batchToSingleSchnorr_uniform_discreteLog hwidth hcap hqPoly hboundPoly hpkLenPoly
      hwq hpk hcomp hcap_le hq hbound
  refine ⟨k', Control', hfin', m', tapes, states, C_d, D_d, c₁, d₁, B,
    hBpoly, htime, hppt, hBwithin, fun n => ?_⟩
  have hsingle := hcore n
  have hbatch := F.succProbability_batchSchnorrGame_le n (description n) (width n) (bound n)
    (adv n) fun keys hk entries st hmem =>
      F.schnorrKeyGen_length_le_and_logged_bound (hpk n) (hbound n) hk hmem
  exact hbatch.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity)) le_rfl)

end DecodablePrimeOrderGroupFamily

/-! ### 2. Unconditional `0`-query soundness tightness witnesses and `SuccWithin` refutations -/

/-- `0`-query `2`-entry cancelling-key Schnorr batch forger outputting
`[⟨pk, msg, (encode (generator d), [true])⟩, ⟨-pk, msg, (encode (generator d), [true])⟩]`, making
zero signing and zero random-oracle queries on every key. -/
@[expose] def batchSchnorrCancelPairForger (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (msg : List Bool) :
    ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry) :=
  fun _ pk =>
    let sig := encProd encBits encBits (F.encode d (F.generator d), [true])
    pure [⟨pk, msg, sig⟩, ⟨F.encodeGroupNeg d pk, msg, sig⟩]

/-- `batchSchnorrCancelPairForger` issues zero external queries on every parameter and key. -/
theorem isQueryBounded_batchSchnorrCancelPairForger (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (msg : List Bool) (n : ℕ) (pk : List Bool) :
    (batchSchnorrCancelPairForger F d msg n pk).IsQueryBounded 0 :=
  .pure _ 0

/-- `batchSchnorrCancelPairForger` is uniform strict oracle PPT (`ComputableInPolyTime`). -/
theorem isOraclePPT_batchSchnorrCancelPairForger (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (msg : List Bool) :
    IsOraclePPT (encList encWordSchnorrBatchEntry) (batchSchnorrCancelPairForger F d msg) := by
  have _ := F.toPrimeOrderGroupFamily.computableInPolyTime_encodeGroupNeg
    (ComputableInPolyTime.const (encIn := encProd encUnary encBits) d) (.snd _ _)
  realize_ppt [batchSchnorrCancelPairForger]

/-- `0`-query `2`-entry shared-PK BLS batch forger outputting `[⟨msg, sig0⟩, ⟨msg, sig0⟩]`,
making zero signing and zero random-oracle queries on every key. -/
@[expose] def batchBLSZeroSigForger (sig0 msg : List Bool) :
    ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry) :=
  fun _ _ => pure [⟨msg, sig0⟩, ⟨msg, sig0⟩]

/-- `batchBLSZeroSigForger` issues zero external queries on every parameter and key. -/
theorem isQueryBounded_batchBLSZeroSigForger (sig0 msg : List Bool) (n : ℕ) (pk : List Bool) :
    (batchBLSZeroSigForger sig0 msg n pk).IsQueryBounded 0 :=
  .pure _ 0

/-- `batchBLSZeroSigForger` is uniform strict oracle PPT (`ComputableInPolyTime`). -/
theorem isOraclePPT_batchBLSZeroSigForger (sig0 msg : List Bool) :
    IsOraclePPT (encList encWordBLSBatchEntry) (batchBLSZeroSigForger sig0 msg) := by
  realize_ppt [batchBLSZeroSigForger]

section SharpnessHelpers

private theorem inv_card_le_uniform_pair_map {α : Type*} [Fintype α] [Nonempty α]
    (f : α → α → Bool) (φ : α → α) (hφ : ∀ a, f a (φ a) = true) :
    ((Fintype.card α : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((PMF.uniformOfFintype (Fin 2 → α)).map fun v => f (v 0) (v 1)) true := by
  let : DecidableEq α := Classical.decEq α
  let pair : α → Fin 2 → α := fun a i => if i = 0 then a else φ a
  have hinj : Function.Injective pair := fun a b h => by
    simpa [pair] using congrFun h 0
  have hpos : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [PMF.map_apply, tsum_fintype]
  calc ((Fintype.card α : ℕ) : ℝ≥0∞)⁻¹
      = (Fintype.card α : ℝ≥0∞) * (((Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞))⁻¹) := by
          rw [ENNReal.mul_inv (Or.inl hpos) (Or.inl htop), ← mul_assoc,
            ENNReal.mul_inv_cancel hpos htop, one_mul]
    _ = ∑ _a : α, (PMF.uniformOfFintype (Fin 2 → α)) (pair _a) := by
          simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, pow_two,
            Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ v ∈ Finset.univ.image pair,
          if true = f (v 0) (v 1) then (PMF.uniformOfFintype (Fin 2 → α)) v else 0 := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          refine Finset.sum_congr rfl fun a _ => ?_
          have h0 : pair a 0 = a := rfl
          have h1 : pair a 1 = φ a := rfl
          simp only [h0, h1, hφ a, ↓reduceIte]
    _ ≤ ∑ v : Fin 2 → α,
          if true = f (v 0) (v 1) then (PMF.uniformOfFintype (Fin 2 → α)) v else 0 :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

private def matchPair {β : Type} (good : β → β → Bool) : List β → Bool
  | [a, b] => good a b
  | _ => false

private theorem inv_pow_le_replicate2_sampleList_eq (ℓ : ℕ) :
    ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((ProbComp.eval (OracleComp.replicate 2 (BitString.sampleList ℓ))).map
        (matchPair fun b₀ b₁ => decide (b₀ = b₁))) true := by
  have hcard : Fintype.card (BitString ℓ) = 2 ^ ℓ := by
    simp [BitString, Fintype.card_fin]
  rw [← hcard]
  refine (inv_card_le_uniform_pair_map (fun a b : BitString ℓ => decide (a = b)) id
    fun _ => decide_eq_true rfl).trans_eq ?_
  simp only [ProbComp.eval_replicate_sampleList, PMF.map_comp]
  congr 2
  funext v
  simp only [Function.comp_apply, matchPair, List.ofFn_succ, List.ofFn_zero, List.map_cons,
    List.map_nil, Fin.isValue, decide_eq_decide]
  exact List.ofFn_injective.eq_iff.symm

private theorem inv_order_sub_one_le_replicate2_sampleNonzeroExp_eq
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((ProbComp.eval (OracleComp.replicate 2 (F.sampleNonzeroExp n d))).map
        (matchPair fun w₀ w₁ => decide (w₀ = w₁))) true := by
  let μ := ProbComp.eval (F.sampleNonzeroExp n d)
  let S := Finset.Ico 1 (F.order d)
  have hcard : S.card = F.order d - 1 := by simp [S]
  have hzero : ∀ w ∉ S, μ w = 0 := fun w hw => by
    by_contra hne
    exact hw (Finset.mem_Ico.mpr
      (F.mem_support_sampleNonzeroExp n d ((PMF.mem_support_iff _ _).mpr hne)))
  have hrep : ((ProbComp.eval (OracleComp.replicate 2 (F.sampleNonzeroExp n d))).map
      (matchPair fun w₀ w₁ => decide (w₀ = w₁))) true = ∑ w ∈ S, μ w * μ w := by
    simp only [OracleComp.replicate, List.replicate_succ, List.replicate_zero, List.mapM_cons,
      List.mapM_nil, pmf_norm, PMF.map_bind, PMF.pure_map, matchPair, PMF.bind_apply,
      PMF.pure_apply]
    rw [tsum_eq_sum (s := S) fun w hw => by
      simp [show (F.sampleNonzeroExp n d).eval w = 0 from hzero w hw]]
    refine Finset.sum_congr rfl fun w _ => congrArg (μ w * ·) ?_
    rw [tsum_eq_single w fun w' hw' => by simp [Ne.symm hw']]
    simp [μ]
  have hsum1 : ∑ w ∈ S, (μ w).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun w _ => PMF.apply_ne_top μ w,
      (tsum_eq_sum (s := S) hzero).symm.trans μ.tsum_coe, ENNReal.toReal_one]
  have hSpos : (0 : ℝ) < S.card := by
    rw [hcard]
    exact_mod_cast Nat.sub_pos_of_lt (F.prime_order d).one_lt
  have hq0 : ((F.order d - 1 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt)
  rw [← ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr hq0) (PMF.apply_ne_top _ true),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, hrep,
    ENNReal.toReal_sum fun w _ => ENNReal.mul_ne_top (PMF.apply_ne_top μ w) (PMF.apply_ne_top μ w),
    ← hcard, inv_le_iff_one_le_mul₀ hSpos, mul_comm]
  simp_rw [ENNReal.toReal_mul, ← sq]
  simpa [hsum1] using sq_sum_le_card_mul_sum_sq (s := S) (f := fun w => (μ w).toReal)

private theorem one_sub_mul_inv_le_eval_sampleNonzeroExp (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < F.order d) :
    (((1 - (1 / 2 ^ n : ℝ≥0)) * ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      ProbComp.eval (F.sampleNonzeroExp n d) r := by
  rw [PrimeOrderGroupFamily.sampleNonzeroExp, ProbComp.eval_map,
    show r = (r - 1) + 1 by omega, PMF.map_apply_of_injective _ (add_left_injective 1)]
  have hdiv : ((F.order d - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + (encNat (F.order d)).length) ≤
      1 / (2 : ℝ) ^ n := by
    rw [Nat.add_comm n, pow_add, ← div_div, div_le_div_iff_of_pos_right (by positivity),
      div_le_one (by positivity)]
    exact_mod_cast (Nat.sub_le (F.order d) 1).trans (by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self (F.order d)).le)
  have hpow : (1 / 2 ^ n : ℝ≥0) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) zero_le
  rw [← ENNReal.toReal_le_toReal ENNReal.coe_ne_top (PMF.apply_ne_top _ _), ENNReal.coe_toReal,
    NNReal.coe_mul, NNReal.coe_sub hpow, NNReal.coe_one, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_inv, NNReal.coe_natCast]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hdiv 1) (by positivity)).trans
    (ProbComp.le_eval_sampleModNat_toReal (by omega))

end SharpnessHelpers

namespace DecodablePrimeOrderGroupFamily

private theorem isValidSchnorrBatchEntry_genSig (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {u : F.Carrier d} (hu : u ≠ 0) (msg : List Bool) :
    F.isValidSchnorrBatchEntry d
      ⟨F.encode d u, msg, encProd encBits encBits (F.encode d (F.generator d), [true])⟩ = true := by
  have hne : (F.encode d u != F.encode d 0) = true :=
    bne_iff_ne.mpr fun h => hu (F.encode_injective d h)
  have hgenNe : (F.encode d (F.generator d) != F.encode d 0) = true :=
    bne_iff_ne.mpr fun h => F.generator_ne_zero d (F.encode_injective d h)
  have hsc : F.isScalarWord d [true] = true := by
    rw [PrimeOrderGroupFamily.isScalarWord_eq_true_iff]
    refine ⟨((1 : ℕ) : ZMod (F.order d)), ?_⟩
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ZMod.val_natCast_of_lt (F.prime_order d).one_lt]
    rfl
  simp only [DecodablePrimeOrderGroupFamily.isValidSchnorrBatchEntry,
    (Decoder.bits.pair Decoder.bits).decode_enc, F.isElem_encode, hne, hgenNe, beq_self_eq_true,
    hsc, Bool.and_self]

private theorem batchSchnorrCheck_cancelPair_of_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {u : F.Carrier d} (hu : u ≠ 0) (msg c : List Bool) {w : ℕ}
    (hw : w % F.order d ≠ 0) :
    let sig := encProd encBits encBits (F.encode d (F.generator d), [true])
    F.batchSchnorrCheck d
      [⟨F.encode d u, msg, sig⟩, ⟨F.encodeGroupNeg d (F.encode d u), msg, sig⟩]
      [c, c] [w, w] = true := by
  dsimp only
  rw [F.encodeGroupNeg_encode d u]
  let sig := encProd encBits encBits (F.encode d (F.generator d), [true])
  let entries : List WordSchnorrBatchEntry :=
    [⟨F.encode d u, msg, sig⟩, ⟨F.encode d (-u), msg, sig⟩]
  have hval : ∀ i : Fin entries.length, F.isValidSchnorrBatchEntry d entries[i] = true :=
    fun i => by
    fin_cases i
    · exact F.isValidSchnorrBatchEntry_genSig d hu msg
    · exact F.isValidSchnorrBatchEntry_genSig d (neg_ne_zero.mpr hu) msg
  rw [F.batchSchnorrCheck_iff_batchVerifySchnorr d entries [c, c] [w, w] (by simp [entries])
    rfl rfl (fun i => by fin_cases i <;> exact hw)
    (fun i => match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => -u) (fun _ => F.generator d)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> exact ((Decoder.bits.pair Decoder.bits).decode_enc _).symm ▸ rfl)
    hval]
  change (∑ i : Fin 2, _) • F.generator d = (∑ i : Fin 2, _) + ∑ i : Fin 2, _
  simp only [decodeSchnorrEntry, Fin.sum_univ_two, Fin.getElem_fin, Fin.val_cast, Fin.val_zero,
    Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, sig, entries,
    (Decoder.bits.pair Decoder.bits).decode_enc, show ofBits [true] = 1 from rfl,
    Nat.cast_one, mul_one, add_smul, smul_neg, add_neg_cancel, add_zero]

private theorem cancelPair_schnorr_bind_le {β : Type} [DecidableEq β]
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (msg : List Bool)
    (sampleW : ProbComp β) (toW : β → ℕ)
    (htoW : ∀ b ∈ (ProbComp.eval sampleW).support, toW b % F.order d ≠ 0)
    (ver : List WordSchnorrBatchEntry → FunctionOracleComp Unit Bool)
    (hver : ∀ (u : F.Carrier d), u ≠ 0 →
      let pk := F.encode d u
      let sig := encProd encBits encBits (F.encode d (F.generator d), [true])
      let entries : List WordSchnorrBatchEntry :=
        [⟨pk, msg, sig⟩, ⟨F.encodeGroupNeg d pk, msg, sig⟩]
      ver entries = do
        let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query ((), e.hashKey)
        let ws ← ProbOracleComp.sample (OracleComp.replicate 2 sampleW)
        return F.batchSchnorrCheck d entries cs (ws.map toW)) :
    ((ProbComp.eval (OracleComp.replicate 2 sampleW)).map
      (matchPair fun b₀ b₁ => decide (b₀ = b₁))) true ≤
    ((ProbComp.eval (F.nonzeroSigKeyGen n d)).bind fun keys =>
      let sig := encProd encBits encBits (F.encode d (F.generator d), [true])
      let entries : List WordSchnorrBatchEntry :=
        [⟨keys.1, msg, sig⟩, ⟨F.encodeGroupNeg d keys.1, msg, sig⟩]
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st =>
          ((Protocols.ROMSignature.oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
        (ver entries) []).bind fun res => PMF.pure res.1) true := by
  dsimp only
  refine PMF.le_bind_apply_on_support _ fun ⟨pk, sk⟩ hk => ?_
  obtain ⟨α, hα, rfl, _⟩ := F.mem_support_eval_nonzeroSigKeyGen n d hk
  set u := α • F.generator d
  have hu : u ≠ 0 := fun h0 => hα ((F.smul_generator_injective d) (by simpa [u] using h0))
  rw [hver u hu]
  simp only [matchPair, Protocols.ROMSignature.oracle, memoize, List.lookup_nil, List.lookup_cons,
    WordSchnorrBatchEntry.hashKey, (Decoder.bits.pair Decoder.bits).decode_enc, beq_self_eq_true,
    StateT.run, runWith_norm, pmf_norm, OracleComp.replicate, List.replicate_succ,
    List.replicate_zero, List.mapM_cons, List.mapM_nil, PMF.map_bind, PMF.pure_map]
  refine PMF.le_bind_apply_on_support _ fun c _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun b₀ hb₀ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun b₁ _ => ?_
  by_cases hb : b₀ = b₁
  · subst hb
    have hok := F.batchSchnorrCheck_cancelPair_of_eq d hu msg (List.take m (List.ofFn c))
      (htoW b₀ hb₀)
    simp only [List.map_cons, List.map_nil, hok, decide_true, le_rfl]
  · simp [hb]

/-- **Sharp `0`-query `(2 ^ ℓ)⁻¹` soundness lower bound for `batchSchnorrSmallGame`:** across every
prime-order group family `F`, parameter `n`, group `d`, challenge width `m`, positive weight length
`0 < ℓ`, and message `msg`, the `0`-query `2`-entry cancelling-key forger
`batchSchnorrCancelPairForger F d msg` wins with probability at least `(2 ^ ℓ)⁻¹`. -/
theorem inv_pow_le_succProbability_batchSchnorrSmallGame_cancelPair
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (msg : List Bool) :
    (2 ^ ℓ : ℝ≥0)⁻¹ ≤ Game.succProbability
      (F.batchSchnorrSmallGame n d m ℓ (batchSchnorrCancelPairForger F d msg n)) := by
  have hle : ((ProbComp.eval (OracleComp.replicate 2 (BitString.sampleList ℓ))).map
        (matchPair fun b₀ b₁ => decide (b₀ = b₁))) true ≤
      (F.batchSchnorrSmallGame n d m ℓ (batchSchnorrCancelPairForger F d msg n)) true := by
    have hcore := F.cancelPair_schnorr_bind_le n d m msg (BitString.sampleList ℓ)
      (fun b => 1 + ofBits b % (F.order d - 1)) (fun b _ => by
        have := Nat.mod_lt (ofBits b) (Nat.sub_pos_of_lt (F.prime_order d).one_lt)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
      (F.batchVerifySchnorrWordSmall d m ℓ) (fun u hu => by
        have hv0 := F.isValidSchnorrBatchEntry_genSig d hu msg
        have hv1 := F.isValidSchnorrBatchEntry_genSig d (neg_ne_zero.mpr hu) msg
        simp only [DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall,
          F.encodeGroupNeg_encode d u, List.isEmpty_cons, Bool.not_false, hℓ, decide_true,
          List.all_cons, List.all_nil, hv0, hv1, Bool.and_self, ↓reduceIte,
          List.length_cons, List.length_nil, Nat.zero_add, show 1 + 1 = 2 from rfl])
    simpa only [DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame, batchSchnorrCancelPairForger,
      runLoggedForger, routeWordProgram, runWith_norm, pmf_norm, List.map_nil, List.any_cons,
      List.any_nil, List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false,
      beq_self_eq_true, Bool.true_or] using hcore
  have hpow0 : (2 ^ ℓ : ℝ≥0) ≠ 0 := pow_ne_zero ℓ two_ne_zero
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  refine (le_of_eq ?_).trans ((inv_pow_le_replicate2_sampleList_eq ℓ).trans hle)
  simp only [ENNReal.coe_inv hpow0, ENNReal.coe_pow, ENNReal.coe_ofNat, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **Concrete `Game.SuccWithin` refutation for `batchSchnorrSmallGame`:** any resource predicate
`Within` admitting the `0`-query strict-PPT forger
`batchSchnorrCancelPairForger F (description n) msg` at `(n, r)` with `0 < weightBits n` cannot
satisfy `Game.SuccWithin` at any threshold `ε n r < (2 ^ weightBits n)⁻¹`. -/
theorem not_batchSchnorrSmall_succWithin_of_lt (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (width weightBits : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hℓ : 0 < weightBits n)
    (hw : Within n r (batchSchnorrCancelPairForger F (description n) msg))
    (hε : ε n r < (2 ^ weightBits n : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun A k => F.batchSchnorrSmallGame k (description k) (width k) (weightBits k) (A k))
        Within ε :=
  Game.SuccWithin.not_of_lt n r (batchSchnorrCancelPairForger F (description n) msg) hw
    (lt_of_lt_of_le hε
      (F.inv_pow_le_succProbability_batchSchnorrSmallGame_cancelPair n (description n) (width n)
        hℓ msg))

/-- **Sharp `0`-query `(F.order d - 1)⁻¹` soundness lower bound for `batchSchnorrGame`:**
across every `F`, `n`, `d`, `m`, and `msg`, `batchSchnorrCancelPairForger F d msg` wins full-scalar
`batchSchnorrGame` with probability at least `((F.order d - 1 : ℕ) : ℝ≥0)⁻¹` (strictly positive in
every cryptographic prime regime, proved by Cauchy-Schwarz on two i.i.d. `sampleNonzeroExp` draws).
-/
theorem inv_order_sub_le_succProbability_batchSchnorrGame_cancelPair
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (msg : List Bool) :
    ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ ≤ Game.succProbability
      (F.batchSchnorrGame n d m (batchSchnorrCancelPairForger F d msg n)) := by
  have hle : ((ProbComp.eval (OracleComp.replicate 2 (F.sampleNonzeroExp n d))).map
        (matchPair fun w₀ w₁ => decide (w₀ = w₁))) true ≤
      (F.batchSchnorrGame n d m (batchSchnorrCancelPairForger F d msg n)) true := by
    have hcore := F.cancelPair_schnorr_bind_le n d m msg (F.sampleNonzeroExp n d) (fun w => w)
      (fun w hw => by
        obtain ⟨_, hlt⟩ := F.mem_support_sampleNonzeroExp n d hw
        rw [Nat.mod_eq_of_lt hlt]; omega)
      (F.batchVerifySchnorrWord n d m) (fun u hu => by
        have hv0 := F.isValidSchnorrBatchEntry_genSig d hu msg
        have hv1 := F.isValidSchnorrBatchEntry_genSig d (neg_ne_zero.mpr hu) msg
        simp only [DecodablePrimeOrderGroupFamily.batchVerifySchnorrWord,
          F.encodeGroupNeg_encode d u, List.isEmpty_cons, Bool.not_false,
          List.all_cons, List.all_nil, hv0, hv1, Bool.and_self, ↓reduceIte, List.length_cons,
          List.length_nil, Nat.zero_add, show 1 + 1 = 2 from rfl, List.map_id_fun', id_eq])
    simpa only [DecodablePrimeOrderGroupFamily.batchSchnorrGame, batchSchnorrCancelPairForger,
      runLoggedForger, routeWordProgram, runWith_norm, pmf_norm, List.map_nil, List.any_cons,
      List.any_nil, List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_false,
      beq_self_eq_true, Bool.true_or] using hcore
  have hq0 : ((F.order d - 1 : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt)
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  refine (le_of_eq ?_).trans
    ((inv_order_sub_one_le_replicate2_sampleNonzeroExp_eq F.toPrimeOrderGroupFamily n d).trans hle)
  simp only [ENNReal.coe_inv hq0, ENNReal.coe_natCast]

/-- **Concrete `Game.SuccWithin` refutation for `batchSchnorrGame`:** any resource predicate
`Within` admitting `batchSchnorrCancelPairForger F (description n) msg` at `(n, r)` cannot
satisfy `Game.SuccWithin` at any threshold `ε n r < ((F.order (description n) - 1 : ℕ) : ℝ≥0)⁻¹`.
-/
theorem not_batchSchnorr_succWithin_of_lt (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchSchnorrCancelPairForger F (description n) msg))
    (hε : ε n r < ((F.order (description n) - 1 : ℕ) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun A k => F.batchSchnorrGame k (description k) (width k) (A k)) Within ε :=
  Game.SuccWithin.not_of_lt n r (batchSchnorrCancelPairForger F (description n) msg) hw
    (lt_of_lt_of_le hε
      (F.inv_order_sub_le_succProbability_batchSchnorrGame_cancelPair n (description n) (width n)
        msg))

end DecodablePrimeOrderGroupFamily

namespace BiDecodablePairingGroupFamily

private theorem batchBLSCheckShared_zeroPair_of_sum_zero (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (u : P.G₁.Carrier d) (hu : u ≠ 0) (msg : List Bool) (hEl : P.G₀.Carrier d)
    (hh : hEl ≠ 0) {w₀ w₁ : ℕ} (hw₀ : w₀ % P.G₀.order d ≠ 0) (hw₁ : w₁ % P.G₀.order d ≠ 0)
    (hsum : ((w₀ + w₁ : ℕ) : ZMod (P.G₀.order d)) = 0) :
    P.batchBLSCheckShared d (P.G₁.encode d u)
      [⟨msg, P.G₀.encode d 0⟩, ⟨msg, P.G₀.encode d 0⟩]
      [P.G₀.encode d hEl, P.G₀.encode d hEl] [w₀, w₁] = true := by
  rw [P.batchBLSCheckShared_iff_batchVerifyPairingShared d u hu _ _ _ (by simp) rfl rfl
    (fun i => match i with | ⟨0, _⟩ => hw₀ | ⟨1, _⟩ => hw₁) (fun _ => 0) (fun _ => hEl)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) (fun _ => hh)]
  change (P.pair d) (∑ i : Fin 2, _) (P.G₁.generator d) = (P.pair d) (∑ i : Fin 2, _) u
  simp only [Fin.sum_univ_two, Fin.getElem_fin, Fin.val_cast, Fin.val_zero, Fin.val_one,
    List.getElem_cons_zero, List.getElem_cons_succ, smul_zero, add_zero, ← add_smul, ← Nat.cast_add,
    hsum, zero_smul, map_zero, LinearMap.zero_apply]

private theorem one_sub_mul_inv_le_blsZeroPair_of_ne_zero (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u : P.G₁.Carrier d) (hu : u ≠ 0) (limit : ℕ)
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit) (msg : List Bool)
    (h : P.G₀.Carrier d) (hh : h ≠ 0) :
    (((1 - (1 / 2 ^ n : ℝ≥0)) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun w₀ =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun w₁ =>
          PMF.pure ((decide ((List.take (limit + 1) (P.G₀.encode d h)).length ≤ limit) &&
            decide ((List.take (limit + 1) (P.G₀.encode d h)).length ≤ limit)) &&
            P.batchBLSCheckShared d (P.G₁.encode d u)
              [⟨msg, P.G₀.encode d 0⟩, ⟨msg, P.G₀.encode d 0⟩]
              [List.take (limit + 1) (P.G₀.encode d h),
                List.take (limit + 1) (P.G₀.encode d h)] [w₀, w₁])) true := by
  refine PMF.le_bind_apply_on_support _ fun w₀ hw₀ => ?_
  obtain ⟨hw₀1, hw₀lt⟩ := P.G₀.mem_support_sampleNonzeroExp n d hw₀
  let w₁ := P.G₀.order d - w₀
  have hok := P.batchBLSCheckShared_zeroPair_of_sum_zero d u hu msg h hh
    (by rw [Nat.mod_eq_of_lt hw₀lt]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega : w₁ < P.G₀.order d)]; omega)
    (by rw [show w₀ + w₁ = P.G₀.order d by omega, ZMod.natCast_self])
  have htake : List.take (limit + 1) (P.G₀.encode d h) = P.G₀.encode d h :=
    List.take_of_length_le ((hlim h).trans (Nat.le_succ limit))
  rw [PMF.bind_apply]
  refine (one_sub_mul_inv_le_eval_sampleNonzeroExp P.G₀ n d (r := w₁) (by omega)
    (by omega)).trans ?_
  refine le_trans (le_of_eq ?_) (le_tsum _ w₁)
  simp only [htake, hlim h, decide_true, Bool.and_self, hok, PMF.pure_apply_self, mul_one]

/-- **Sharp `0`-query `(1 - 1 / 2 ^ n) * (P.G₀.order d)⁻¹` soundness lower bound for
`batchBLSGame`:** across every bi-decodable pairing family `P`, `n`, prime-order group `d`,
`limit` covering all encoded `G₀` elements, and `msg`,
`batchBLSZeroSigForger (P.G₀.encode d 0) msg` wins `batchBLSGame` with probability at least
`(1 - (1 / 2 ^ n : ℝ≥0)) * (P.G₀.order d : ℝ≥0)⁻¹` (strictly positive for every `n ≥ 1` and every
prime group order). -/
theorem inv_order_sub_le_succProbability_batchBLSGame_zeroSig
    (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (limit : ℕ) (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    (msg : List Bool) :
    (1 - (1 / 2 ^ n : ℝ≥0)) * (P.G₀.order d : ℝ≥0)⁻¹ ≤ Game.succProbability
      (P.batchBLSGame n d limit (batchBLSZeroSigForger (P.G₀.encode d 0) msg n)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hlimPos : 0 < limit := Nat.pos_of_ne_zero fun h0 =>
    P.G₀.generator_ne_zero d (P.G₀.encode_injective d
      ((List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (h0 ▸ hlim (P.G₀.generator d)))).trans
        (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (h0 ▸ hlim 0))).symm))
  let c : ℝ≥0 := (1 - (1 / 2 ^ n : ℝ≥0)) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0)⁻¹
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d :=
    Nat.card_eq_fintype_card.symm.trans (P.G₀.card_carrier d)
  have hcardProd : (((1 - (1 / 2 ^ n : ℝ≥0)) * (P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞) := by
    have hq0 : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
    have hq1 : ((P.G₀.order d - 1 : ℕ) : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (P.G₀.prime_order d).one_lt)
    rw [← ENNReal.coe_natCast (P.G₀.order d - 1), ← ENNReal.coe_natCast (P.G₀.order d),
      ← ENNReal.coe_inv hq0, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    congr 1
    dsimp only [c]
    rw [show ((P.G₀.order d - 1 : ℕ) : ℝ≥0) * (P.G₀.order d : ℝ≥0)⁻¹ *
        ((1 - (1 / 2 ^ n : ℝ≥0)) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0)⁻¹) =
      (1 - (1 / 2 ^ n : ℝ≥0)) * (P.G₀.order d : ℝ≥0)⁻¹ *
        (((P.G₀.order d - 1 : ℕ) : ℝ≥0) * ((P.G₀.order d - 1 : ℕ) : ℝ≥0)⁻¹) by ring,
      mul_inv_cancel₀ hq1, mul_one]
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  simp only [BiDecodablePairingGroupFamily.batchBLSGame, batchBLSZeroSigForger, runLoggedForger,
    routeWordProgram, BiDecodablePairingGroupFamily.batchVerifyBLSWordShared, List.isEmpty_cons,
    Bool.not_false, hlimPos, decide_true, Bool.and_true, List.length_cons, List.length_nil,
    Nat.zero_add, OracleComp.replicate, List.replicate_succ, List.replicate_zero, List.mapM_cons,
    List.mapM_nil, runWith_norm, pmf_norm, List.map_nil, List.any_cons, List.any_nil,
    List.contains_nil, Bool.or_false, Bool.true_or]
  refine PMF.le_bind_apply_on_support _ fun ⟨pk, sk⟩ hk => ?_
  obtain ⟨α, hα, rfl, _⟩ := P.G₁.toFamily.mem_support_eval_nonzeroSigKeyGen n d hk
  let α' : ZMod (P.G₀.order d) := α
  set u : P.G₁.Carrier d := α' • P.G₁.generator d
  have hu : u ≠ 0 := fun h0 =>
    hα ((P.G₁.toFamily.smul_generator_injective d) (by simpa [u, α'] using h0))
  have hpkOk : (P.isElem₁ (d, P.G₁.encode d u) && (P.G₁.encode d u != P.G₁.encode d 0)) = true :=
    Bool.and_eq_true_iff.mpr
      ⟨P.G₁Dec.isElem_encode d u, bne_iff_ne.mpr fun h => hu (P.G₁.encode_injective d h)⟩
  simp only [hpkOk, ↓reduceIte, Protocols.ROMSignature.oracle, memoize, List.lookup_nil,
    List.lookup_cons, beq_self_eq_true, StateT.run, runWith_norm, pmf_norm, List.all_cons,
    List.all_nil, Bool.and_true]
  rw [PMF.bind_apply, tsum_fintype]
  calc (((1 - (1 / 2 ^ n : ℝ≥0)) * (P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)
      = ∑ _h ∈ (Finset.univ : Finset (P.G₀.Carrier d)).erase 0,
          (PMF.uniformOfFintype (P.G₀.Carrier d)) _h * (c : ℝ≥0∞) := by
        simp only [PMF.uniformOfFintype_apply, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, nsmul_eq_mul,
          ← mul_assoc, hcardProd]
    _ ≤ ∑ h ∈ (Finset.univ : Finset (P.G₀.Carrier d)).erase 0, _ :=
        Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
          (P.one_sub_mul_inv_le_blsZeroPair_of_ne_zero n d u hu limit hlim msg h
            (Finset.ne_of_mem_erase hh)) zero_le
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)

/-- **Concrete `Game.SuccWithin` refutation for `batchBLSGame`:** any resource predicate `Within`
admitting `batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg` at `(n, r)` cannot satisfy
`Game.SuccWithin` at any threshold `ε n r < (1 - 1 / 2 ^ n) * (P.G₀.order (description n))⁻¹`. -/
theorem not_batchBLS_succWithin_of_lt (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (limit : ℕ → ℕ)
    (hlim : ∀ n (h : P.G₀.Carrier (description n)),
      (P.G₀.encode (description n) h).length ≤ limit n)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg))
    (hε : ε n r < (1 - (1 / 2 ^ n : ℝ≥0)) * (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun A k => P.batchBLSGame k (description k) (limit k) (A k)) Within ε :=
  Game.SuccWithin.not_of_lt n r (batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg) hw
    (lt_of_lt_of_le hε
      (P.inv_order_sub_le_succProbability_batchBLSGame_zeroSig n (description n) (limit n)
        (hlim n) msg))

end BiDecodablePairingGroupFamily

end Cslib.Crypto
