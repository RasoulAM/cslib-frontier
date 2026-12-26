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
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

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
  `batchSchnorrCancelPairForger` (a `2`-entry cancelling-key pair `[pk, -pk]`) and
  `batchBLSZeroSigForger` (a `2`-entry duplicate zero-signature pair) make `0` external queries
  and establish concrete lower bounds `(1 - (F.order d)⁻¹ - 1 / 2 ^ n) * (2 ^ ℓ)⁻¹` (small-exponent
  Schnorr, `0 < ℓ`), `(F.order d)⁻¹ - 3 / 2 ^ n` (full-scalar Schnorr), and
  `(P.G₀.order d)⁻¹ - 3 / 2 ^ n` (shared-PK BLS), refuting any `Game.SuccWithin` claim strictly
  below those soundness floors over arbitrary admitting resource predicates.

## Main definitions

* `Cslib.Crypto.batchSchnorrCancelPairForger`: `0`-query `2`-entry cancelling-key zero-signature
  Schnorr batch forger.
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
    {keys : List Bool × List Bool} (hk : keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support)
    {entries : List WordSchnorrBatchEntry}
    {st : List (List Bool × List Bool) × List (List Bool × BitString m)}
    (hmem : (entries, st) ∈ (ProbOracleComp.runWith
      (wordLoggedHandler (encBitString m) (F.schnorrNativeROMScheme n d m) keys.2)
      (adv keys.1) ([], [])).support) :
    entries.length ≤ bound := by
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hk
  obtain ⟨α, _, rfl⟩ := hk
  exact hbound _ (hpk (α • F.generator d)) _ _ _ _ _ hmem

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
`((F.order d - 1)⁻¹ + (2 ^ ℓ)⁻¹)`. -/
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
            (((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + (2 ^ ℓ : ℝ≥0)⁻¹) := by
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
            (((F.order (description n) - 1 : ℕ) : ℝ≥0)⁻¹ + (2 ^ weightBits n : ℝ≥0)⁻¹) := by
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
`((F.order d - 1)⁻¹ + bound / 2 ^ n)`. -/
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
            (((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + (bound : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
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
            (((F.order (description n) - 1 : ℕ) : ℝ≥0)⁻¹ + (bound n : ℝ≥0) / (2 ^ n : ℝ≥0)) := by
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
`[⟨pk, msg, (encode 0, [])⟩, ⟨-pk, msg, (encode 0, [])⟩]`, making zero signing and zero
random-oracle queries on every key. -/
@[expose] def batchSchnorrCancelPairForger (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (msg : List Bool) :
    ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry) :=
  fun _ pk =>
    let sig := encProd encBits encBits (F.encode d 0, [])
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
    ((2 ^ ℓ : ℝ≥0)⁻¹ : ℝ) ≤
      (((ProbComp.eval (OracleComp.replicate 2 (BitString.sampleList ℓ))).map
        (matchPair fun b₀ b₁ => decide (b₀ = b₁))) true).toReal := by
  have hge : ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ ≤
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
  have hr := ENNReal.toReal_mono (PMF.apply_ne_top _ true) hge
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast] at hr
  simpa only [Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_ofNat] using hr

private theorem eval_sampleExp_zero_toReal_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    (((ProbComp.eval (F.sampleExp n d)).map
      fun t : ℕ => decide ((0 : ZMod (F.order d)) = (t : ZMod (F.order d)))) true).toReal ≤
      (F.order d : ℝ)⁻¹ + (1 / 2 ^ n : ℝ≥0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have h := NNReal.coe_le_coe.mpr (Game.succProbability_le_add_of_advantage_le
    (F.advantage_bind_sampleExp_le n d fun t => PMF.pure (decide (0 = t))))
  rw [PMF.map]
  simpa only [Function.comp_def, NNReal.coe_add, Game.coe_succProbability,
    PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card, ennreal_toReal] using h

private theorem inv_sub_two_div_le_replicate2_sampleNonzeroExp (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (good : ℕ → ℕ → Bool)
    (hmatch : have : NeZero (F.order d - 1) := ⟨Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt⟩
      ∃ φ : ZMod (F.order d - 1) → ZMod (F.order d - 1),
        ∀ v₀, good (v₀.val + 1) ((φ v₀).val + 1) = true) :
    ((F.order d - 1 : ℕ) : ℝ)⁻¹ - 2 * ((1 / 2 ^ n : ℝ≥0) : ℝ) ≤
      (((ProbComp.eval (OracleComp.replicate 2 (F.sampleNonzeroExp n d))).map
        (matchPair good)) true).toReal := by
  have : NeZero (F.order d - 1) := ⟨Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt⟩
  obtain ⟨φ, hφ⟩ := hmatch
  have hclose := ((F.closeTo_replicate_sampleNonzeroExp n d 2).map (matchPair good)) {true}
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.map_comp] at hclose
  have hunif : ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((PMF.uniformOfFintype (Fin 2 → ZMod (F.order d - 1))).map
        fun v => matchPair good (List.ofFn fun i => (v i).val + 1)) true := by
    rw [show (fun v : Fin 2 → ZMod (F.order d - 1) =>
          matchPair good (List.ofFn fun i => (v i).val + 1)) =
        fun v => good ((v 0).val + 1) ((v 1).val + 1) from funext fun _ => rfl]
    simpa only [ZMod.card] using
      inv_card_le_uniform_pair_map (fun a b => good (a.val + 1) (b.val + 1)) φ hφ
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩) (hunif.trans hclose)
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.coe_toReal] at hr
  have h2 : ((((2 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) = 2 * ((1 / 2 ^ n : ℝ≥0) : ℝ) := by
    push_cast; ring
  linarith

private theorem real_inv_sub_three_le_prod {q : ℕ} (hq : q.Prime) {y full : ℝ≥0} {pA pW : ℝ}
    (hA : pA ≤ (q : ℝ)⁻¹ + y) (hW : ((q - 1 : ℕ) : ℝ)⁻¹ - 2 * y ≤ pW)
    (hfull : (1 - pA) * pW ≤ full) :
    (q : ℝ≥0)⁻¹ - 3 * y ≤ full := by
  rcases le_or_gt (q : ℝ≥0)⁻¹ (3 * y) with hle | hlt
  · exact (tsub_eq_zero_of_le hle).symm ▸ zero_le
  have h1 : 1 < q := hq.one_lt
  have hqPos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1Pos : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast (by omega : 0 < q - 1)
  let x : ℝ := (q : ℝ)⁻¹; let x1 : ℝ := ((q - 1 : ℕ) : ℝ)⁻¹
  have h3y : 3 * (y : ℝ) < x := by simpa [x] using NNReal.coe_lt_coe.mpr hlt
  have hprod : (1 - x) * x1 = x := by
    have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have : (q : ℝ) ≠ 0 := hqPos.ne'; have : (q : ℝ) - 1 ≠ 0 := by linarith
    simp only [x, x1, hsub]; field_simp
  have hx1_le : x1 ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q - 1))
  have hx_le : x ≤ 1 / 2 := by
    simpa [x, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq.two_le)
  have hx_le_x1 : x ≤ x1 := inv_anti₀ hq1Pos (by exact_mod_cast Nat.sub_le q 1)
  have hy0 : (0 : ℝ) ≤ y := y.coe_nonneg
  rw [← NNReal.coe_le_coe, NNReal.coe_sub hlt.le, NNReal.coe_inv, NNReal.coe_natCast,
    NNReal.coe_mul, NNReal.coe_ofNat]
  refine le_trans ?_ ((mul_le_mul (by linarith : 1 - x - y ≤ 1 - pA)
    (by simpa [x1] using hW : x1 - 2 * y ≤ pW) (by linarith) (by linarith)).trans hfull)
  nlinarith [sq_nonneg (y : ℝ), mul_nonneg hy0 (show 0 ≤ 1 - x1 by linarith),
    mul_nonneg hy0 (show 0 ≤ x by positivity)]

private theorem real_one_sub_mul_inv_pow_le_prod {q ℓ : ℕ} {y full : ℝ≥0} {pA pW : ℝ}
    (hA : pA ≤ (q : ℝ)⁻¹ + y) (hW : ((2 ^ ℓ : ℝ≥0)⁻¹ : ℝ) ≤ pW)
    (hfull : (1 - pA) * pW ≤ full) :
    (1 - (q : ℝ≥0)⁻¹ - y) * (2 ^ ℓ : ℝ≥0)⁻¹ ≤ full := by
  rcases le_or_gt (1 : ℝ≥0) ((q : ℝ≥0)⁻¹ + y) with hle | hlt
  · have hz : (1 - (q : ℝ≥0)⁻¹ - y : ℝ≥0) = 0 := by
      rw [tsub_tsub, tsub_eq_zero_of_le hle]
    rw [hz, zero_mul]
    exact zero_le
  have h1 : (q : ℝ≥0)⁻¹ ≤ 1 := (le_add_right le_rfl).trans hlt.le
  have h2 : y ≤ 1 - (q : ℝ≥0)⁻¹ := by
    rw [le_tsub_iff_left h1]
    exact (add_comm (q : ℝ≥0)⁻¹ y ▸ hlt.le)
  have h1' : (q : ℝ)⁻¹ + (y : ℝ) < 1 := by
    simpa [NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast] using NNReal.coe_lt_coe.mpr hlt
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub h2, NNReal.coe_sub h1, NNReal.coe_one,
    NNReal.coe_inv, NNReal.coe_natCast]
  exact (mul_le_mul (by linarith) hW (by positivity) (by linarith)).trans hfull

private theorem exists_sum_zero_mod_order {q : ℕ} (hq : q.Prime) :
    have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt hq.one_lt⟩
    ∃ φ : ZMod (q - 1) → ZMod (q - 1),
      ∀ v₀, decide (((v₀.val + 1 + ((φ v₀).val + 1) : ℕ) : ZMod q) = 0) = true := by
  have hq1 : 1 < q := hq.one_lt
  have : NeZero (q - 1) := ⟨by omega⟩
  refine ⟨fun v₀ => ((q - 2 - v₀.val : ℕ) : ZMod (q - 1)), fun v₀ => ?_⟩
  have hvlt : v₀.val < q - 1 := v₀.val_lt
  have hval : (((q - 2 - v₀.val : ℕ) : ZMod (q - 1))).val = q - 2 - v₀.val :=
    ZMod.val_natCast_of_lt (by omega)
  rw [hval, show v₀.val + 1 + (q - 2 - v₀.val + 1) = q by omega, ZMod.natCast_self]
  exact decide_eq_true rfl

private theorem inv_order_sub_three_le_of_bind_and_le (FWeight : PrimeOrderGroupFamily)
    (n : ℕ) (dW : FWeight.Desc) (sampleK : ProbComp ℕ)
    (hK : (((ProbComp.eval sampleK).map
      fun t : ℕ => decide ((0 : ZMod (FWeight.order dW)) = (t : ZMod (FWeight.order dW))))
      true).toReal ≤ (FWeight.order dW : ℝ)⁻¹ + (1 / 2 ^ n : ℝ≥0))
    (good : ℕ → ℕ → Bool)
    (hmatch : have : NeZero (FWeight.order dW - 1) :=
        ⟨Nat.sub_ne_zero_of_lt (FWeight.prime_order dW).one_lt⟩
      ∃ φ : ZMod (FWeight.order dW - 1) → ZMod (FWeight.order dW - 1),
        ∀ v₀, good (v₀.val + 1) ((φ v₀).val + 1) = true)
    (game : Game)
    (hle : ((ProbComp.eval sampleK).bind fun α =>
        ((ProbComp.eval (OracleComp.replicate 2 (FWeight.sampleNonzeroExp n dW))).map
          (matchPair good)).bind
          fun b => PMF.pure (!decide ((0 : ZMod (FWeight.order dW)) =
            (α : ZMod (FWeight.order dW))) && b)) true ≤ game true) :
    (FWeight.order dW : ℝ≥0)⁻¹ - (3 / 2 ^ n : ℝ≥0) ≤ Game.succProbability game := by
  have hW := inv_sub_two_div_le_replicate2_sampleNonzeroExp FWeight n dW good hmatch
  have h3 : (3 / 2 ^ n : ℝ≥0) = 3 * (1 / 2 ^ n : ℝ≥0) := by ring
  rw [h3]
  refine real_inv_sub_three_le_prod (FWeight.prime_order dW) hK hW ?_
  rw [PMF.bind_and_apply_true, PMF.map_not_true] at hle
  ennreal_to_real at hle
  simpa only [Game.coe_succProbability, PMF.map_id'] using hle

end SharpnessHelpers

namespace DecodablePrimeOrderGroupFamily

private theorem isValidSchnorrBatchEntry_zeroSig (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {u : F.Carrier d} (hu : u ≠ 0) (msg : List Bool) :
    F.isValidSchnorrBatchEntry d
      ⟨F.encode d u, msg, encProd encBits encBits (F.encode d 0, [])⟩ = true := by
  have hne : (F.encode d u != F.encode d 0) = true :=
    bne_iff_ne.mpr fun h => hu (F.encode_injective d h)
  simp only [DecodablePrimeOrderGroupFamily.isValidSchnorrBatchEntry,
    (Decoder.bits.pair Decoder.bits).decode_enc, F.isElem_encode, hne, beq_self_eq_true,
    PrimeOrderGroupFamily.isScalarWord_nil, Bool.and_self]

private theorem batchSchnorrCheck_cancelPair_of_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {u : F.Carrier d} (hu : u ≠ 0) (msg c : List Bool) {w : ℕ}
    (hw : w % F.order d ≠ 0) :
    let sig := encProd encBits encBits (F.encode d 0, [])
    F.batchSchnorrCheck d
      [⟨F.encode d u, msg, sig⟩, ⟨F.encodeGroupNeg d (F.encode d u), msg, sig⟩]
      [c, c] [w, w] = true := by
  dsimp only
  rw [F.encodeGroupNeg_encode d u]
  let sig := encProd encBits encBits (F.encode d 0, [])
  let entries : List WordSchnorrBatchEntry :=
    [⟨F.encode d u, msg, sig⟩, ⟨F.encode d (-u), msg, sig⟩]
  have hval : ∀ i : Fin entries.length, F.isValidSchnorrBatchEntry d entries[i] = true :=
    fun i => by
    fin_cases i
    · exact F.isValidSchnorrBatchEntry_zeroSig d hu msg
    · exact F.isValidSchnorrBatchEntry_zeroSig d (neg_ne_zero.mpr hu) msg
  rw [F.batchSchnorrCheck_iff_batchVerifySchnorr d entries [c, c] [w, w] (by simp [entries])
    rfl rfl (fun i => by fin_cases i <;> exact hw)
    (fun i => match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => -u) (fun _ => 0)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> exact ((Decoder.bits.pair Decoder.bits).decode_enc _).symm ▸ rfl)
    hval]
  change (∑ i : Fin 2, _) • F.generator d = (∑ i : Fin 2, _) + ∑ i : Fin 2, _
  simp only [decodeSchnorrEntry, Fin.sum_univ_two, Fin.getElem_fin, Fin.val_cast, Fin.val_zero,
    Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, sig, entries,
    (Decoder.bits.pair Decoder.bits).decode_enc, show ofBits ([] : List Bool) = 0 from rfl,
    Nat.cast_zero, mul_zero, add_zero, zero_smul, smul_zero, smul_neg, add_neg_cancel]

private theorem cancelPair_schnorr_bind_le {β : Type} [DecidableEq β]
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (msg : List Bool)
    (sampleW : ProbComp β) (toW : β → ℕ)
    (htoW : ∀ b ∈ (ProbComp.eval sampleW).support, toW b % F.order d ≠ 0)
    (ver : List WordSchnorrBatchEntry → FunctionOracleComp Unit Bool)
    (hver : ∀ (u : F.Carrier d), u ≠ 0 →
      let pk := F.encode d u
      let entries : List WordSchnorrBatchEntry :=
        [⟨pk, msg, encProd encBits encBits (F.encode d 0, [])⟩,
         ⟨F.encodeGroupNeg d pk, msg, encProd encBits encBits (F.encode d 0, [])⟩]
      ver entries = do
        let cs ← entries.mapM fun e => List.take m <$> ProbOracleComp.query ((), e.hashKey)
        let ws ← ProbOracleComp.sample (OracleComp.replicate 2 sampleW)
        return F.batchSchnorrCheck d entries cs (ws.map toW)) :
    let eZ : ℕ → Bool := fun t => decide ((0 : ZMod (F.order d)) = (t : ZMod (F.order d)))
    let gW : Game := (ProbComp.eval (OracleComp.replicate 2 sampleW)).map
      (matchPair fun b₀ b₁ => decide (b₀ = b₁))
    ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
      gW.bind fun b => PMF.pure (!eZ α && b)) true ≤
    ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
      let pk := F.encode d ((α : ZMod (F.order d)) • F.generator d)
      let entries : List WordSchnorrBatchEntry :=
        [⟨pk, msg, encProd encBits encBits (F.encode d 0, [])⟩,
         ⟨F.encodeGroupNeg d pk, msg, encProd encBits encBits (F.encode d 0, [])⟩]
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st =>
          ((Protocols.ROMSignature.oracle (BitString m) q.2).run st).map (Prod.map List.ofFn id))
        (ver entries) []).bind fun res => PMF.pure res.1) true := by
  dsimp only
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  by_cases hα : (α : ZMod (F.order d)) = 0
  · simp [hα]
  · set u := (α : ZMod (F.order d)) • F.generator d
    have hu : u ≠ 0 := fun h0 => hα ((F.smul_generator_injective d) (by simpa [u] using h0))
    rw [hver u hu]
    simp only [Ne.symm hα, decide_false, Bool.not_false, Bool.true_and, matchPair,
      Protocols.ROMSignature.oracle, memoize, List.lookup_nil, List.lookup_cons,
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

/-- **Sharp `0`-query `(1 - (F.order d)⁻¹ - 2 ^ (-n)) * (2 ^ ℓ)⁻¹` soundness lower bound for
`batchSchnorrSmallGame`:** across every prime-order group family `F`, parameter `n`, group `d`,
challenge width `m`, positive weight length `0 < ℓ`, and message `msg`, the `0`-query `2`-entry
cancelling-key forger `batchSchnorrCancelPairForger F d msg` wins with probability at least
`(1 - (F.order d)⁻¹ - 1 / 2 ^ n) * (2 ^ ℓ)⁻¹`. -/
theorem inv_pow_le_succProbability_batchSchnorrSmallGame_cancelPair
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (msg : List Bool) :
    (1 - (F.order d : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) * (2 ^ ℓ : ℝ≥0)⁻¹ ≤ Game.succProbability
      (F.batchSchnorrSmallGame n d m ℓ (batchSchnorrCancelPairForger F d msg n)) := by
  have hle : ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        ((ProbComp.eval (OracleComp.replicate 2 (BitString.sampleList ℓ))).map
          (matchPair fun b₀ b₁ => decide (b₀ = b₁))).bind fun b =>
          PMF.pure (!decide ((0 : ZMod (F.order d)) = (α : ZMod (F.order d))) && b)) true ≤
      (F.batchSchnorrSmallGame n d m ℓ (batchSchnorrCancelPairForger F d msg n)) true := by
    have hcore := F.cancelPair_schnorr_bind_le n d m msg (BitString.sampleList ℓ)
      (fun b => 1 + ofBits b % (F.order d - 1)) (fun b _ => by
        have := Nat.mod_lt (ofBits b) (Nat.sub_pos_of_lt (F.prime_order d).one_lt)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)
      (F.batchVerifySchnorrWordSmall d m ℓ) (fun u hu => by
        have hv0 := F.isValidSchnorrBatchEntry_zeroSig d hu msg
        have hv1 := F.isValidSchnorrBatchEntry_zeroSig d (neg_ne_zero.mpr hu) msg
        simp only [DecodablePrimeOrderGroupFamily.batchVerifySchnorrWordSmall,
          F.encodeGroupNeg_encode d u, List.isEmpty_cons, Bool.not_false, hℓ, decide_true,
          List.all_cons, List.all_nil, hv0, hv1, Bool.and_self, ↓reduceIte,
          List.length_cons, List.length_nil, Nat.zero_add, show 1 + 1 = 2 from rfl])
    simpa only [DecodablePrimeOrderGroupFamily.batchSchnorrSmallGame, batchSchnorrCancelPairForger,
      runLoggedForger, routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      runWith_norm, pmf_norm, List.map_nil, List.any_cons, List.any_nil, List.contains_nil,
      Bool.not_false, Bool.and_true, Bool.or_false, beq_self_eq_true, Bool.true_or] using hcore
  refine real_one_sub_mul_inv_pow_le_prod (eval_sampleExp_zero_toReal_le F.toPrimeOrderGroupFamily
    n d) (inv_pow_le_replicate2_sampleList_eq ℓ) ?_
  rw [PMF.bind_and_apply_true, PMF.map_not_true] at hle
  ennreal_to_real at hle
  simpa only [Game.coe_succProbability, PMF.map_id'] using hle

/-- **Concrete `Game.SuccWithin` refutation for `batchSchnorrSmallGame`:** any resource predicate
`Within` admitting the `0`-query strict-PPT forger
`batchSchnorrCancelPairForger F (description n) msg` at `(n, r)` with `0 < weightBits n` cannot
satisfy `Game.SuccWithin` at any threshold
`ε n r < (1 - (F.order (description n))⁻¹ - 1 / 2 ^ n) * (2 ^ weightBits n)⁻¹`. -/
theorem not_batchSchnorrSmall_succWithin_of_lt (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (width weightBits : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hℓ : 0 < weightBits n)
    (hw : Within n r (batchSchnorrCancelPairForger F (description n) msg))
    (hε : ε n r < (1 - (F.order (description n) : ℝ≥0)⁻¹ - (1 / 2 ^ n : ℝ≥0)) *
      (2 ^ weightBits n : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun A k => F.batchSchnorrSmallGame k (description k) (width k) (weightBits k) (A k))
        Within ε :=
  Game.SuccWithin.not_of_lt n r (batchSchnorrCancelPairForger F (description n) msg) hw
    (lt_of_lt_of_le hε
      (F.inv_pow_le_succProbability_batchSchnorrSmallGame_cancelPair n (description n) (width n)
        hℓ msg))

/-- **Sharp `0`-query `(F.order d)⁻¹ - 3 / 2 ^ n` soundness lower bound for `batchSchnorrGame`:**
across every `F`, `n`, `d`, `m`, and `msg`, `batchSchnorrCancelPairForger F d msg` wins full-scalar
`batchSchnorrGame` with probability at least `(F.order d)⁻¹ - 3 / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_batchSchnorrGame_cancelPair
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) (msg : List Bool) :
    (F.order d : ℝ≥0)⁻¹ - (3 / 2 ^ n : ℝ≥0) ≤ Game.succProbability
      (F.batchSchnorrGame n d m (batchSchnorrCancelPairForger F d msg n)) := by
  have hle : ((ProbComp.eval (F.sampleExp n d)).bind fun α =>
        ((ProbComp.eval (OracleComp.replicate 2 (F.sampleNonzeroExp n d))).map
          (matchPair fun w₀ w₁ => decide (w₀ = w₁))).bind fun b =>
          PMF.pure (!decide ((0 : ZMod (F.order d)) = (α : ZMod (F.order d))) && b)) true ≤
      (F.batchSchnorrGame n d m (batchSchnorrCancelPairForger F d msg n)) true := by
    have hcore := F.cancelPair_schnorr_bind_le n d m msg (F.sampleNonzeroExp n d) (fun w => w)
      (fun w hw => by
        obtain ⟨_, hlt⟩ := F.mem_support_sampleNonzeroExp n d hw
        rw [Nat.mod_eq_of_lt hlt]; omega)
      (F.batchVerifySchnorrWord n d m) (fun u hu => by
        have hv0 := F.isValidSchnorrBatchEntry_zeroSig d hu msg
        have hv1 := F.isValidSchnorrBatchEntry_zeroSig d (neg_ne_zero.mpr hu) msg
        simp only [DecodablePrimeOrderGroupFamily.batchVerifySchnorrWord,
          F.encodeGroupNeg_encode d u, List.isEmpty_cons, Bool.not_false,
          List.all_cons, List.all_nil, hv0, hv1, Bool.and_self, ↓reduceIte, List.length_cons,
          List.length_nil, Nat.zero_add, show 1 + 1 = 2 from rfl, List.map_id_fun', id_eq])
    simpa only [DecodablePrimeOrderGroupFamily.batchSchnorrGame, batchSchnorrCancelPairForger,
      runLoggedForger, routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      runWith_norm, pmf_norm, List.map_nil, List.any_cons, List.any_nil, List.contains_nil,
      Bool.not_false, Bool.and_true, Bool.or_false, beq_self_eq_true, Bool.true_or] using hcore
  exact inv_order_sub_three_le_of_bind_and_le F.toPrimeOrderGroupFamily n d
    (F.sampleExp n d) (eval_sampleExp_zero_toReal_le F.toPrimeOrderGroupFamily n d)
    (fun w₀ w₁ => decide (w₀ = w₁)) ⟨id, fun _ => decide_eq_true rfl⟩ _ hle

/-- **Concrete `Game.SuccWithin` refutation for `batchSchnorrGame`:** any resource predicate
`Within` admitting `batchSchnorrCancelPairForger F (description n) msg` at `(n, r)` cannot
satisfy `Game.SuccWithin` at any threshold `ε n r < (F.order (description n))⁻¹ - 3 / 2 ^ n`. -/
theorem not_batchSchnorr_succWithin_of_lt (F : DecodablePrimeOrderGroupFamily)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordSchnorrBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchSchnorrCancelPairForger F (description n) msg))
    (hε : ε n r < (F.order (description n) : ℝ≥0)⁻¹ - (3 / 2 ^ n : ℝ≥0)) :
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
    {w₀ w₁ : ℕ} (hw₀ : w₀ % P.G₀.order d ≠ 0) (hw₁ : w₁ % P.G₀.order d ≠ 0)
    (hsum : ((w₀ + w₁ : ℕ) : ZMod (P.G₀.order d)) = 0) :
    P.batchBLSCheckShared d (P.G₁.encode d u)
      [⟨msg, P.G₀.encode d 0⟩, ⟨msg, P.G₀.encode d 0⟩]
      [P.G₀.encode d hEl, P.G₀.encode d hEl] [w₀, w₁] = true := by
  rw [P.batchBLSCheckShared_iff_batchVerifyPairingShared d u hu _ _ _ (by simp) rfl rfl
    (fun i => match i with | ⟨0, _⟩ => hw₀ | ⟨1, _⟩ => hw₁) (fun _ => 0) (fun _ => hEl)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)]
  change (P.pair d) (∑ i : Fin 2, _) (P.G₁.generator d) = (P.pair d) (∑ i : Fin 2, _) u
  simp only [Fin.sum_univ_two, Fin.getElem_fin, Fin.val_cast, Fin.val_zero, Fin.val_one,
    List.getElem_cons_zero, List.getElem_cons_succ, smul_zero, add_zero, ← add_smul, ← Nat.cast_add,
    hsum, zero_smul, map_zero, LinearMap.zero_apply]

/-- **Sharp `0`-query `(P.G₀.order d)⁻¹ - 3 / 2 ^ n` soundness lower bound for `batchBLSGame`:**
across every bi-decodable pairing family `P`, `n`, prime-order group `d`, `limit` covering all
encoded `G₀` elements, and `msg`, `batchBLSZeroSigForger (P.G₀.encode d 0) msg` wins `batchBLSGame`
with probability at least `(P.G₀.order d)⁻¹ - 3 / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_batchBLSGame_zeroSig
    (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (limit : ℕ) (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    (msg : List Bool) :
    (P.G₀.order d : ℝ≥0)⁻¹ - (3 / 2 ^ n : ℝ≥0) ≤ Game.succProbability
      (P.batchBLSGame n d limit (batchBLSZeroSigForger (P.G₀.encode d 0) msg n)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let eZ : ℕ → Bool := fun t => decide ((0 : ZMod (P.G₀.order d)) = (t : ZMod (P.G₀.order d)))
  let gW : Game := (ProbComp.eval (OracleComp.replicate 2 (P.G₀.sampleNonzeroExp n d))).map
    (matchPair fun w₀ w₁ => decide (((w₀ + w₁ : ℕ) : ZMod (P.G₀.order d)) = 0))
  have hle : ((ProbComp.eval (P.G₁.toFamily.sampleExp n d)).bind fun α =>
        gW.bind fun b => PMF.pure (!eZ α && b)) true ≤
      (P.batchBLSGame n d limit (batchBLSZeroSigForger (P.G₀.encode d 0) msg n)) true := by
    simp only [BiDecodablePairingGroupFamily.batchBLSGame, batchBLSZeroSigForger, runLoggedForger,
      routeWordProgram, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
      PrimeOrderGroupFamily.Companion.toFamily,
      BiDecodablePairingGroupFamily.batchVerifyBLSWordShared, List.isEmpty_cons, Bool.not_false,
      Bool.and_true, List.length_cons, List.length_nil, Nat.zero_add, OracleComp.replicate,
      List.replicate_succ, List.replicate_zero, List.mapM_cons, List.mapM_nil, runWith_norm,
      pmf_norm, List.map_nil, List.any_cons, List.any_nil, List.contains_nil, Bool.or_false,
      Bool.true_or]
    refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
    by_cases hα : (α : ZMod (P.G₀.order d)) = 0
    · simp [eZ, hα]
    · set u := (α : ZMod (P.G₀.order d)) • P.G₁.generator d
      have hu : u ≠ 0 := fun h0 =>
        hα ((P.G₁.toFamily.smul_generator_injective d) (by simpa [u] using h0))
      have hpkOk : (P.isElem₁ (d, P.G₁.encode d u) && (P.G₁.encode d u != P.G₁.encode d 0)) =
          true := Bool.and_eq_true_iff.mpr
        ⟨P.G₁Dec.isElem_encode d u, bne_iff_ne.mpr fun h => hu (P.G₁.encode_injective d h)⟩
      simp only [eZ, Ne.symm hα, decide_false, Bool.not_false, Bool.true_and, hpkOk, ↓reduceIte,
        matchPair, Protocols.ROMSignature.oracle, memoize, List.lookup_nil, List.lookup_cons,
        beq_self_eq_true, StateT.run, runWith_norm, pmf_norm, gW, OracleComp.replicate,
        List.replicate_succ, List.replicate_zero, List.mapM_cons, List.mapM_nil, PMF.map_bind,
        PMF.pure_map]
      refine PMF.le_bind_apply_on_support _ fun h _ => ?_
      refine PMF.bind_apply_mono_on_support _ true fun w₀ hw₀ => ?_
      refine PMF.bind_apply_mono_on_support _ true fun w₁ hw₁ => ?_
      by_cases hsum : ((w₀ + w₁ : ℕ) : ZMod (P.G₀.order d)) = 0
      · obtain ⟨_, hlt₀⟩ := P.G₀.mem_support_sampleNonzeroExp n d hw₀
        obtain ⟨_, hlt₁⟩ := P.G₀.mem_support_sampleNonzeroExp n d hw₁
        have hnz₀ : w₀ % P.G₀.order d ≠ 0 := by rw [Nat.mod_eq_of_lt hlt₀]; omega
        have hnz₁ : w₁ % P.G₀.order d ≠ 0 := by rw [Nat.mod_eq_of_lt hlt₁]; omega
        have hok := P.batchBLSCheckShared_zeroPair_of_sum_zero d u hu msg h hnz₀ hnz₁ hsum
        simp only [List.take_of_length_le (hlim h), hok, hsum, decide_true, le_rfl]
      · simp only [hsum, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  exact inv_order_sub_three_le_of_bind_and_le P.G₀ n d (P.G₁.toFamily.sampleExp n d)
    (eval_sampleExp_zero_toReal_le P.G₁.toFamily n d)
    (fun w₀ w₁ => decide (((w₀ + w₁ : ℕ) : ZMod (P.G₀.order d)) = 0))
    (exists_sum_zero_mod_order (P.G₀.prime_order d)) _ hle

/-- **Concrete `Game.SuccWithin` refutation for `batchBLSGame`:** any resource predicate `Within`
admitting `batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg` at `(n, r)` cannot satisfy
`Game.SuccWithin` at any threshold `ε n r < (P.G₀.order (description n))⁻¹ - 3 / 2 ^ n`. -/
theorem not_batchBLS_succWithin_of_lt (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (limit : ℕ → ℕ)
    (hlim : ∀ n (h : P.G₀.Carrier (description n)),
      (P.G₀.encode (description n) h).length ≤ limit n)
    {Resource : Type*} {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool (List WordBLSBatchEntry)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (msg : List Bool)
    (hw : Within n r (batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹ - (3 / 2 ^ n : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun A k => P.batchBLSGame k (description k) (limit k) (A k)) Within ε :=
  Game.SuccWithin.not_of_lt n r (batchBLSZeroSigForger (P.G₀.encode (description n) 0) msg) hw
    (lt_of_lt_of_le hε
      (P.inv_order_sub_le_succProbability_batchBLSGame_zeroSig n (description n) (limit n)
        (hlim n) msg))

end BiDecodablePairingGroupFamily

end Cslib.Crypto
