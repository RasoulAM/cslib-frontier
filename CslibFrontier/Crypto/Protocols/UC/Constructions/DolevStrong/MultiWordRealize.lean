/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordSim
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certification and Computational UC Emulation for Multi-Session Dolev–Strong

Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: general
adversaries are restricted to `SteadyAdversaryAdmissible`, `#5293`, and `multiDSWordTarget` is
uncapped without `ExecCap`, `#10521`; see the model boundary below).

Certifies the computable multi-session, multi-sender, bounded-payload simulator
`multiDSWordSim n t cap msgCap`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordSim.lean`) as uniform strict
PPT for each fixed `(n, t)` with `n ≥ 1` and polynomial-time computable `cap, msgCap : ℕ → ℕ` (from
unary `κ` to binary `encNat`), proves linear per-step reply-length and state-growth bounds,
state-independent outgoing `WordInterface.requestCost` bounds, `SteadyAdversaryAdmissible` (when
`PolynomiallyBounded msgCap`), and `compSim` closure, and derives exact `0`-error concrete
(`Computational.ConcreteWitness`, `Computational.ConcreteEmulates` over
`Computational.RuntimeBudget`) and asymptotic (`Computational.Witness`, `Computational.EmulatesOn`)
UC emulation of `(fMultiBCWord n cap msgCap).toProtocol` by `multiDSWordProtocol n t cap msgCap`
(execution-equal to `compose (multiDSHybrid n t cap msgCap) (fMultiSyncSigWord n (t + 1) cap
msgCap).toProtocol` via `exec_multiDSWordProtocol_eq_compose`). Both arbitrary-threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`) and dishonest-majority `t = n - 1` (all `C : Finset (Fin n)`)
theorems are provided.

## Reuse of `dsWordSim_exists_stepBound`, shared lemmas, and `SteadyAdversaryAdmissible`

Rather than duplicating `dsWordSim`'s oracle-PPT handler, potential-padded codec, or shared
broadcast/Dolev–Strong port lemmas, the private certificate extracts one `PPTCertificate` per
sender from `dsWordSim_exists_stepBound`, fixes its codec at `κ = 0` (since `dsWordSim` ignores
`κ`), wraps the family in `multiBCTableCodec`, substitutes `multiDSLiftSimQuery` at the word level
via `IsOraclePPTOn.isOraclePPTOn_simulate`, and directly reuses `computable_bcBackQFits`,
`length_broadcastBackPort_decode_status_le`, `length_multiDSNetReject_le`, `pollSubmitted`, and
`computable_pollSubmitted`.
Because `multiDSClampReply` projects every `b`-bit-truncated reply to a word of length at most
`2 * min (msgCap κ) b + 3 * n + 6` bits:

* `multiDSWordSim_exists_stepBound` gives constants `cR, cS` (depending only on fixed `(n, t)`) with
  reply excess at most `cR * (|request| + 1)` and additive state growth at most
  `cS * (|request| + min (msgCap p.secParam) p.replyBound + 1)`, with no `PolynomiallyBounded`
  hypothesis on `cap` or `msgCap`.
* `isCostBounded_multiDSWordSim` bounds each activation's outgoing `WordInterface.requestCost` by
  `2 * (|request| + msgCap κ + n + 6)`, independently of the stored simulator state.
* `steadyAdversaryAdmissible_multiDSWordSim` replaces `min (msgCap κ) p.replyBound` by a polynomial
  upper bound on `msgCap κ` whenever `PolynomiallyBounded msgCap`, yielding a
  `replyBound`-independent growth certificate and a uniform unary request-cost budget (unlike
  uncapped `dsWordSim`, whose `poll` reply is unbounded).
* `isPPT_compSim_multiDSWordSim` composes `multiDSWordSim` with any `SteadyAdversaryAdmissible`
  adversary via `SteadyAdversaryAdmissible.isPPT_compSim` (without needing
  `PolynomiallyBounded msgCap`).

All profile definitions in this module are computable; the internal state codec of
`multiDSWordSim_isPPT` is `noncomputable` (extracted from `dsWordSim_exists_stepBound`), while its
`PPTCertificate` certifies uniform multi-tape Turing machines. `ComputableInPolyTime.of_finite` is
called only on the fixed finite corruption-set type `Finset (Fin n)` (to encode fresh per-sender
initial session states), alongside `IsOraclePPTOn.finite_cases` on `Fin n`; never on `List Bool`
payloads, chains, or session indices.

## Scope and model boundary

Every result lives in this library's fixed-party, static-corruption, pull-based, monolithic-state,
uniform strict-PPT word-port UC model over the local (simulator-emulated, not `GlobalSetup`) ideal
`fMultiSyncSigWord` hybrid, with zero computational hardness assumptions. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

* **Fixed `(n, t)` and non-polynomial padding constant:** `n ≥ 1` and `t : ℕ` are fixed constants,
  not functions of `κ`. Inheriting `dsGrowthConst n t` (because `dsHybrid` omits the two-value relay
  cap and per-round deduplication of [DolevStrong1983], §4, Theorem 3), the implicit constants are
  exponential in `n * (t + 2)`; strict PPT holds in `κ`, `replyBound`, request length, and state
  length for each fixed `(n, t)`, and Theorem 3's `O(n²)` communication bound is not claimed.
* **No global `Machine.IsReplyBounded` or `StepPolyBounded` claim:** `MultiDSWordSimState n` is
  shared across all `κ` and can store arbitrarily long chains in unreachable states, so no global
  `Machine.IsReplyBounded` bound is claimed, and `StepPolyBounded` omits `κ` and `replyBound`.
* **Adversary restriction and dummy-adversary witnesses:** `multiDSWordSource` and
  `multiDSWordThresholdSource` restrict general adversaries to `SteadyAdversaryAdmissible`
  (`#5293`). `multiDSWordDummyWitness_of_card_le` and `multiDSWordDummyWitness` pair
  `dummyAdversary` directly with `multiDSWordSim` with no `SteadyAdversaryAdmissible` premise.
* **Uncapped target and `RuntimeBudget` floor:** `multiDSWordTarget` is
  `Computational.Profile.all (multiBCNetPort n)` without an `ExecCap` bound (`#10521`). Because the
  distinguishing error is identically `0`, the runtime profiles use
  `Computational.ConcreteProfile.ofRuntime` with reply-cap floor `0` and identity budget map
  `fun _ b => b` (`#11047`).
* **Threshold and dishonest-majority (`t = n - 1`) specialization:** the threshold variants allow
  `C.card ≤ t ∨ C = Finset.univ` (matching `dsWordThresholdSource`). The unconditional variants
  specialize to `t = n - 1` (`n` rounds), covering every `C : Finset (Fin n)` via
  `card_le_pred_or_eq_univ` (matching `dsWord_concreteWitness`..`dsWord_emulatesOn_admissible`).
* **Advice and endpoints:** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice, though
  `eval_exec_multiDSWordProtocol_eq_ideal` and `eval_exec_multiDSWordProtocol_eq_ideal_adv` hold
  pointwise for every `A`, `Z`, `κ`, and `z`. Both endpoints are separately certified uniform strict
  PPT (`multiDSWordProtocol_isPPT`, `fMultiBCWord_isPPT`). Realizing `fMultiSyncSigWord` from
  cryptographic signatures/PKI is outside this module (`#1212`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordThresholdSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordTarget`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordThresholdRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordRuntimeTarget`: asymptotic and
  `Computational.RuntimeBudget`-indexed computational UC profiles (unrestricted and threshold-`t`).

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.isCostBounded_multiDSWordSim`: state-independent outgoing
  `WordInterface.requestCost` bound for `multiDSWordSim`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordSim_exists_stepBound`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.steadyAdversaryAdmissible_multiDSWordSim`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_compSim_multiDSWordSim`: uniform strict-PPT
  certificate, linear reply-length and `min (msgCap κ) replyBound` state-growth bound,
  `SteadyAdversaryAdmissible` certificate under `PolynomiallyBounded msgCap`, and `compSim` closure.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordSource_eligible_dummy`: `dummyAdversary`
  eligibility under `multiDSWordSource` (and definitionally `multiDSWordThresholdSource`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_concreteWitness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_concreteEmulates_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordDummyWitness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordWitness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_emulatesOn_admissible_of_card_le`:
  arbitrary-threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) concrete and asymptotic `0`-error
  strict-PPT UC emulation steps.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordDummyWitness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordWitness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_emulatesOn_admissible`: dishonest-majority
  (`t = n - 1`) concrete and asymptotic `0`-error strict-PPT UC emulation steps across all static
  corruption sets.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc lookup_map_pair map_pair_upsertAssoc)

/-! ### Extracted per-sender simulator certificates and length bounds -/

private abbrev SingleBCQ (n : ℕ) : Type :=
  RoutedNetQ n (BroadcastInput (List Bool)) (BroadcastBackQ n (List Bool))

private abbrev SingleBCR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))

private abbrev MultiDSRealQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n)

private abbrev MultiDSRealR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))

private noncomputable def dsSimSubCert (n t : ℕ) [NeZero n] (sd : Fin n) :
    PPTCertificate (dsWordSim n sd t)
      (WordInterface.net (broadcastRoutedNetPort n)) (WordInterface.net (dsRoutedNetPort n)) :=
  (dsWordSim_exists_stepBound n sd t).choose

private noncomputable abbrev dsSimSubCodec (n t : ℕ) [NeZero n] (C : Finset (Fin n)) (sd : Fin n) :
    WordCodec (DSWordSimState n) :=
  (dsSimSubCert n t sd).codec 0 C

private noncomputable abbrev multiDSSimCodec (n t : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ) :
    StateCodec (multiDSWordSim n t cap msgCap) :=
  fun _ C => multiBCTableCodec (dsSimSubCodec n t C)

private noncomputable def dsSimInitLen (n t : ℕ) [NeZero n] (p : Finset (Fin n) × Fin n) : ℕ :=
  ((dsSimSubCodec n t p.1 p.2).enc (multiDSSimInitSession p.1)).length

private noncomputable def dsSimInitBound (n t : ℕ) [NeZero n] : ℕ :=
  Finset.univ.sup (dsSimInitLen n t)

private theorem le_dsSimInitBound (n t : ℕ) [NeZero n] (C : Finset (Fin n)) (sd : Fin n) :
    ((dsSimSubCodec n t C sd).enc (multiDSSimInitSession C)).length ≤ dsSimInitBound n t :=
  Finset.le_sup (f := dsSimInitLen n t) (Finset.mem_univ (C, sd))

private noncomputable def multiDSSimReplyConst (n t : ℕ) [NeZero n] : ℕ :=
  n + 8 + dsSimInitBound n t

private noncomputable def multiDSSimGrowthConst (n t : ℕ) [NeZero n] : ℕ :=
  2 * (3 * n + 7) * dsGrowthConst n t + 2 * dsSimInitBound n t + 5

private abbrev encBCStatus (n : ℕ) :=
  encSilentOption (encProd (encSilentOption encBits)
    (encProd (encSilentOption (encSilentOption encBits)) (encBroadcastPartySet n)))

private theorem length_clampReply_decode_le {n : ℕ} [NeZero n] (mc b : ℕ) (w : List Bool) :
    ((broadcastRoutedNetPort n).reply
      (multiDSClampReply mc ((multiBCNetPort n).replyDecoder.decode (w.take b)))).length ≤
      2 * min mc b + 3 * n + 6 := by
  have hack : ((broadcastRoutedNetPort n).reply (.inr .ack)).length = 1 := rfl
  cases hdec : (multiBCNetPort n).replyDecoder.decode (w.take b) with
  | inl _ =>
    dsimp only [multiDSClampReply]
    omega
  | inr br =>
    cases br with
    | ack =>
      dsimp only [multiDSClampReply]
      omega
    | status sub out del =>
      cases sub with
      | none =>
        dsimp only [multiDSClampReply]
        omega
      | some m =>
        dsimp only [multiDSClampReply]
        split_ifs with hmc
        · obtain ⟨u, hu, hback⟩ := Decoder.decode_sum_eq_inr hdec
          have hlen := length_broadcastBackPort_decode_status_le hback
          have htake : (true :: u).length ≤ b := hu ▸ List.length_take_le b w
          have hmb : m.length ≤ b := by
            rw [List.length_cons] at htake
            omega
          have hset := length_broadcastPartySetDecoder (∅ : Finset (Fin n))
          have hmin : m.length ≤ min mc b := le_min hmc hmb
          change (encSum (broadcastPartyPort n .bits).reply (encBCStatus n)
            (.inr (some (some m, none, ∅)))).length ≤ _
          enc_len [hset]
        · omega

private def multiDSWordOracleHandler (n : ℕ) [NeZero n] (mc b : ℕ) (k : MultiBCSid n)
    (req : (WordInterface.net (broadcastRoutedNetPort n)).Channel × List Bool) :
    FunctionOracleComp (WordInterface.net (multiBCNetPort n)).Channel (List Bool) :=
  match (broadcastRoutedNetPort n).queryDecoder.decode req.2 with
  | .inl _ => pure ((broadcastRoutedNetPort n).reply (.inl none))
  | .inr bq =>
    if bcBackQFits mc bq = true then
      (fun w => (broadcastRoutedNetPort n).reply
        (multiDSClampReply mc ((multiBCNetPort n).replyDecoder.decode w))) <$>
        (List.take b <$> ProbOracleComp.query
          (spec := fun _ : (WordInterface.net (multiBCNetPort n)).Channel × List Bool => List Bool)
          ((), (multiBCNetPort n).query (.inr (k, bq))))
    else pure ((broadcastRoutedNetPort n).reply (.inr .ack))

private theorem simulate_multiDSWordOracleHandler_eq {n : ℕ} [NeZero n] {α : Type}
    {mc b capIn : ℕ} (hcapIn : 2 * min mc b + 3 * n + 6 ≤ capIn) (k : MultiBCSid n)
    (prog : ProbOracleComp (netSpec (SingleBCQ n) (SingleBCR n)) α) :
    ProbOracleComp.simulate (multiDSWordOracleHandler n mc b k)
        (ProbOracleComp.lowerWith (WordInterface.net (broadcastRoutedNetPort n)) capIn prog) =
      ProbOracleComp.lowerWith (WordInterface.net (multiBCNetPort n)) b
        (ProbOracleComp.simulate (multiDSLiftSimQuery k mc) prog) := by
  let iS := WordInterface.net (broadcastRoutedNetPort n)
  let iM := WordInterface.net (multiBCNetPort n)
  let h := multiDSWordOracleHandler n mc b k
  let dec := (broadcastRoutedNetPort n).replyDecoder.decode
  refine (ProbOracleComp.simulate_simulate (iS.lowerQuery capIn) h prog).trans
    (Eq.trans ?_ (ProbOracleComp.simulate_simulate (multiDSLiftSimQuery k mc)
      (iM.lowerQuery b) prog).symm)
  congr 1 with q : 1
  have hlhs : ProbOracleComp.simulate h (iS.lowerQuery capIn q) =
      dec <$> List.take capIn <$> h ((), (broadcastRoutedNetPort n).query q) := by
    change ProbOracleComp.simulate h (dec <$> List.take capIn <$>
      ProbOracleComp.query (spec := fun _ : iS.Channel × List Bool => List Bool)
        ((), (broadcastRoutedNetPort n).query q)) = _
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rw [hlhs]
  dsimp only [h, multiDSWordOracleHandler]
  rw [(broadcastRoutedNetPort n).queryDecoder.decode_enc]
  have hrt : ∀ r : SingleBCR n, ((broadcastRoutedNetPort n).reply r).length ≤ capIn →
      dec (List.take capIn ((broadcastRoutedNetPort n).reply r)) = r := fun r hr => by
    dsimp only [dec]
    rw [List.take_of_length_le hr, (broadcastRoutedNetPort n).replyDecoder.decode_enc]
  rcases q with _ | bq
  · simp only [multiDSLiftSimQuery, ProbOracleComp.simulate_pure, map_pure]
    exact congrArg pure (hrt (.inl none) (Nat.le_trans (Nat.le_refl 1) (by omega)))
  · dsimp only [multiDSLiftSimQuery]
    split_ifs
    · let qm : ProbOracleComp (fun _ : iM.Channel × List Bool => List Bool) (List Bool) :=
        ProbOracleComp.query ((), (multiBCNetPort n).query (.inr (k, bq)))
      let cl (w : List Bool) : SingleBCR n :=
        multiDSClampReply mc ((multiBCNetPort n).replyDecoder.decode w)
      change dec <$> List.take capIn <$>
          ((fun w => (broadcastRoutedNetPort n).reply (cl w)) <$> (List.take b <$> qm)) =
        multiDSClampReply mc <$>
          ((multiBCNetPort n).replyDecoder.decode <$> (List.take b <$> qm))
      simp only [Functor.map_map]
      exact congrArg (· <$> qm) (funext fun w =>
        hrt (cl (List.take b w)) ((length_clampReply_decode_le mc b w).trans hcapIn))
    · simp only [ProbOracleComp.simulate_pure, map_pure]
      exact congrArg pure (hrt (.inr .ack) (Nat.le_trans (Nat.le_refl 1) (by omega)))

private theorem length_multiDSWordSim_handle_le {n t : ℕ} [NeZero n] (cap msgCap : ℕ → ℕ)
    (p : PPTParam n) (q : MultiDSRealQ n) (tbl : MultiDSWordSimState n)
    (y : MultiDSRealR n × MultiDSWordSimState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (multiBCNetPort n))
      p.replyBound (((multiDSWordSim n t cap msgCap p.secParam p.corrupted).handle q).run tbl))) :
    let encT := encMultiBCTable fun sd => (dsSimSubCodec n t p.corrupted sd).enc
    ((multiDSRoutedNetPort n).reply y.1).length ≤
        (encT tbl).length +
          multiDSSimReplyConst n t * (((multiDSRoutedNetPort n).query q).length + 1) ∧
      (encT y.2).length ≤
        (encT tbl).length + multiDSSimGrowthConst n t *
          (((multiDSRoutedNetPort n).query q).length +
            min (msgCap p.secParam) p.replyBound + 1) := by
  intro encT
  rcases q with _ | nq
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    refine ⟨?_, Nat.le_add_right _ _⟩
    have h1 : ((multiDSRoutedNetPort n).reply (.inl none)).length = 1 := rfl
    dsimp only [multiDSSimReplyConst]
    nlinarith
  · dsimp only [multiDSWordSim, StateT.run] at hy
    split_ifs at hy
    · set k := (multiDSFullNetQEquiv n nq).1
      set iq := (multiDSFullNetQEquiv n nq).2
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hy
      obtain ⟨res, hres, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      have hsub := ProbOracleComp.support_simulate_subset
        (multiDSWordOracleHandler n (msgCap p.secParam) p.replyBound k) _
        (Eq.mp (congrArg (res ∈ OracleComp.support ·)
          (simulate_multiDSWordOracleHandler_eq le_rfl k _).symm) hres)
      obtain ⟨hr, hs⟩ := (dsWordSim_exists_stepBound n k.sender t).choose_spec
        ⟨0, 2 * min (msgCap p.secParam) p.replyBound + 3 * n + 6, p.corrupted⟩
        (.inr iq) (multiDSSimGetSession p.corrupted tbl k) res hsub
      let encV : Fin n → DSWordSimState n ↪ List Bool := fun sd =>
        (dsSimSubCodec n t p.corrupted sd).enc
      have hinit := le_dsSimInitBound n t p.corrupted k.sender
      have hget := length_le_encMultiBCTable_getD encV tbl k (multiDSSimInitSession p.corrupted)
      have hup := length_encMultiBCTable_upsertAssoc_le encV tbl k
        (multiDSSimInitSession p.corrupted) res.2 hinit hs
      have hq0 : 2 * (encMultiBCSid n k).length + ((dsFullNetPort n).query iq).length ≤
          ((multiDSFullNetPort n).query nq).length := length_multiDSFullNetQEquiv_le nq
      have hqR : ((dsRoutedNetPort n).query (.inr iq)).length =
          ((dsFullNetPort n).query iq).length + 1 := rfl
      have hqM : ((multiDSRoutedNetPort n).query (.inr nq)).length =
          ((multiDSFullNetPort n).query nq).length + 1 := rfl
      have hrepEq : ((multiDSRoutedNetPort n).reply res.1).length =
          ((dsRoutedNetPort n).reply res.1).length := rfl
      set qL := ((multiDSRoutedNetPort n).query (.inr nq)).length
      set M := min (msgCap p.secParam) p.replyBound
      have hlin : ((dsRoutedNetPort n).query (.inr iq)).length + (2 * M + 3 * n + 6) + 1 ≤
          (3 * n + 7) * (qL + M + 1) := by nlinarith
      have hg : 2 * (dsGrowthConst n t *
            (((dsRoutedNetPort n).query (.inr iq)).length + (2 * M + 3 * n + 6) + 1)) ≤
          2 * (3 * n + 7) * dsGrowthConst n t * (qL + M + 1) :=
        (Nat.mul_assoc ..).symm.le.trans
          ((Nat.mul_le_mul_left _ hlin).trans_eq (by ring))
      change ((dsRoutedNetPort n).reply res.1).length ≤
        (encV k.sender ((tbl.lookup k).getD (multiDSSimInitSession p.corrupted))).length + _ at hr
      dsimp only [encT, multiDSSimReplyConst, multiDSSimGrowthConst]
      rw [hrepEq]
      constructor
      · nlinarith
      · have hrest : 4 * (encMultiBCSid n k).length + 2 * dsSimInitBound n t + 3 ≤
            (2 * dsSimInitBound n t + 5) * (qL + M + 1) := by nlinarith
        linarith [Nat.add_mul (2 * (3 * n + 7) * dsGrowthConst n t)
          (2 * dsSimInitBound n t + 5) (qL + M + 1)]
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      have hrej : ((multiDSRoutedNetPort n).reply (.inr (multiDSNetReject nq))).length ≤ 8 :=
        Nat.succ_le_succ (length_multiDSNetReject_le nq)
      refine ⟨?_, Nat.le_add_right _ _⟩
      dsimp only [multiDSSimReplyConst]
      nlinarith

/-! ### State-independent outgoing request-cost bound -/

private theorem length_broadcastBackQ_of_fits {n mc : ℕ} [NeZero n]
    {bq : BroadcastBackQ n (List Bool)} (hfit : bcBackQFits mc bq = true) :
    ((broadcastBackPort n .bits).query bq).length ≤ mc + n + 3 := by
  rcases bq with _ | _ | (_ | m) | i
  · exact Nat.le_trans (Nat.le_refl 1) (by omega)
  · exact Nat.le_trans (Nat.le_refl 1) (by omega)
  · exact Nat.le_trans (Nat.le_refl 2) (by omega)
  · have hm : m.length ≤ mc := of_decide_eq_true hfit
    change m.length + 3 ≤ mc + n + 3
    omega
  · have hi : i.val < n := i.isLt
    change (encFinEnum (Fin n) i).length + 2 ≤ mc + n + 3
    enc_len [encFinEnum_fin_apply]

/-- State-independent outgoing `WordInterface.requestCost` bound for `multiDSWordSim`: every
activation at `(κ, C)` on query `q` from any (even unreachable) state `s` spends at most
`2 * (|q| + msgCap κ + n + 6)` request-cost units on `fMultiBCWord`'s routed network port. -/
theorem isCostBounded_multiDSWordSim (n t : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n)) (s : MultiDSWordSimState n) :
    OracleComp.IsCostBounded (WordInterface.net (multiBCNetPort n)).requestCost
      (((multiDSWordSim n t cap msgCap κ C).handle q).run s)
      (2 * (((multiDSRoutedNetPort n).query q).length + msgCap κ + n + 6)) := by
  let B := ((multiDSRoutedNetPort n).query q).length + msgCap κ + n + 6
  rcases q with _ | nq
  · exact .pure _ _
  · dsimp only [multiDSWordSim, StateT.run]
    split_ifs
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      set k := (multiDSFullNetQEquiv n nq).1
      set iq := (multiDSFullNetQEquiv n nq).2
      have hcalls := (dsWordSim_polyBounded n k.sender t κ C).2 (.inr iq)
        (multiDSSimGetSession C s k)
      rw [Polynomial.eval_ofNat] at hcalls
      have hscaled := hcalls.mul_of_le (c := B)
        (cost' := Sum.elim (fun _ => 0) fun _ => B) fun
          | .inl _ => Nat.zero_le _
          | .inr _ => by simp
      refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
        (cost := fun _ => B) (cost' := fun sq => ((multiBCNetPort n).query sq).length + 1)
        (fun sq => ?_) hscaled
      rcases sq with _ | bq
      · exact .pure _ B
      · dsimp only [multiDSLiftSimQuery]
        split_ifs with hfit
        · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
          refine (OracleComp.IsCostBounded.query
            (cost := (WordInterface.net (multiBCNetPort n)).requestCost)
            (Sum.inr (.inr (k, bq)))).mono ?_
          have hbq := length_broadcastBackQ_of_fits hfit
          have hk := length_multiDSFullNetQEquiv_le nq
          have hqM : ((multiDSRoutedNetPort n).query (.inr nq)).length =
              ((multiDSFullNetPort n).query nq).length + 1 := rfl
          change (encSum (multiBCPartyPort n).query
            (encProd (encMultiBCSid n) (broadcastBackPort n .bits).query)
            (.inr (k, bq))).length + 1 ≤ B
          dsimp only [B, k] at hk ⊢
          enc_len
        · exact .pure _ B
    · exact .pure _ _

/-! ### Uniform strict-PPT simulator certificate -/

private theorem computable_optBits_le :
    ComputableInPolyTime
      (fun p : ℕ × Option (List Bool) => p.2.elim true fun m => decide (m.length ≤ p.1))
      (encProd encNat (encSilentOption encBits)) encBool := by
  let E := encProd encNat (encSilentOption encBits)
  have hlen : ComputableInPolyTime
      (fun q : (ℕ × Option (List Bool)) × List Bool => decide (q.2.length ≤ q.1.1))
      (encProd E encBits) encBool :=
    ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.length_bits.comp (by realize_ppt))) (by realize_ppt)
  exact (ComputableInPolyTime.snd encNat (encSilentOption encBits)).optionElimWithInput
    (body := fun (p : ℕ × Option (List Bool)) m => decide (m.length ≤ p.1)) (.const true) hlen

section CertHandle

open Turing.MultiTapeTM.ComputableInPolyTime (fst snd sumInr sumElim const of_eq of_finite
  listLookup_with upsertAssoc_with)

private theorem computable_multiDSClampReply (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun p : ℕ × SingleBCR n => multiDSClampReply p.1 p.2)
      (encProd encNat (multiBCNetPort n).reply) (broadcastRoutedNetPort n).reply := by
  let eO := encSilentOption encBits
  have hopt : ComputableInPolyTime (fun p : ℕ × SingleBCR n => pollSubmitted p.2)
      (encProd encNat (multiBCNetPort n).reply) eO :=
    (computable_pollSubmitted n).comp (snd encNat (multiBCNetPort n).reply)
  have hok := computable_optBits_le.comp ((fst encNat _).prod hopt)
  have hmk : ComputableInPolyTime (fun o : Option (List Bool) =>
      o.elim (Sum.inr none) fun m => Sum.inr (some (some m, (none, (∅ : Finset (Fin n))))))
      eO (encSum (broadcastPartyPort n .bits).reply (encBCStatus n)) := by realize_ppt
  refine (ComputableInPolyTime.ite hok (hmk.comp hopt) (const (.inr none))).of_enc_eq ?_
  rintro ⟨_, _ | (⟨_ | _, _, _⟩ | _)⟩ <;>
    simp only [Function.comp_apply, multiDSClampReply, pollSubmitted, Option.elim,
      decide_eq_true_eq] <;>
    split_ifs <;> rfl

private theorem oppt_multiDSWordOracleHandler {n : ℕ} [NeZero n] {γ : Type}
    {encG : γ ↪ List Bool} {mc b : γ → ℕ} {key : γ → MultiBCSid n}
    (hmc : ComputableInPolyTime mc encG encNat)
    (hb : ComputableInPolyTime b encG encUnary)
    (hkey : ComputableInPolyTime key encG (encMultiBCSid n)) :
    IsOraclePPTOn
      (encStatelessHandlerCall encG
        (encFinite (WordInterface.net (broadcastRoutedNetPort n)).Channel))
      encBits
      (fun pair => multiDSWordOracleHandler n (mc pair.1) (b pair.1) (key pair.1) pair.2) := by
  let chM := (WordInterface.net (multiBCNetPort n)).Channel
  let eB := (broadcastBackPort n .bits).query
  have hf := fst encG eB
  have hs := snd encG eB
  have hreq := ((sumInr (multiBCPartyPort n).query (multiBCBackPort n).query).comp
    ((hkey.comp hf).prod hs)).encoding_comp
  have hpost := ((computable_multiDSClampReply n).comp
    (((hmc.comp hf).comp (fst _ encBits)).prod
      ((multiBCNetPort n).replyDecoder.computableInPolyTime.comp (snd _ encBits)))).encoding_comp
  have hR := IsOraclePPTOn.cond ((computable_bcBackQFits n).comp ((hmc.comp hf).prod hs))
    ((IsOraclePPTOn.query_take (Operation := chM) () hreq (hb.comp hf)).map_with
      (f := fun (z : γ × _) w => (broadcastRoutedNetPort n).reply
        (multiDSClampReply (mc z.1) ((multiBCNetPort n).replyDecoder.decode w))) hpost)
    (const ((broadcastRoutedNetPort n).reply (.inr .ack))).isOraclePPTOn
  have hL : IsOraclePPTOn (Operation := chM) (encProd encG (broadcastPartyPort n .bits).query)
      encBits (fun _ => pure ((broadcastRoutedNetPort n).reply (.inl none))) := by realize_ppt
  let eReq := encProd (encFinite (WordInterface.net (broadcastRoutedNetPort n)).Channel) encBits
  have hprep := (fst encG eReq).prod
    ((broadcastRoutedNetPort n).queryDecoder.computableInPolyTime.comp (snd encG eReq).snd')
  exact ((IsOraclePPTOn.sumElimSnd hL hR).preprocess hprep).of_eq fun ⟨_, _, w⟩ => by
    dsimp only [Function.comp_apply, multiDSWordOracleHandler]
    cases (broadcastRoutedNetPort n).queryDecoder.decode w <;> rfl

private theorem computable_dsSimSub_entryNorm (n t : ℕ) [NeZero n] (sd : Fin n) :
    ComputableInPolyTime
      (fun p : PPTParam n × List Bool =>
        (dsSimSubCodec n t p.1.corrupted sd).enc
          ((dsSimSubCodec n t p.1.corrupted sd).decode p.2))
      (encProd (encPPTParam n) encBits) encBits :=
  (dsSimSubCert n t sd).normalize.comp
    ((by realize_ppt : ComputableInPolyTime
      (fun p : PPTParam n × List Bool => (⟨0, 0, p.1.corrupted⟩ : PPTParam n))
      (encProd (encPPTParam n) encBits) (encPPTParam n)).prod (snd _ _))

private noncomputable abbrev encMultiDSSimCtx (n : ℕ) :=
  encProd (encPPTParam n) (encMultiBCRawTable n)

private abbrev MultiDSSimNetIn (n : ℕ) : Type :=
  (PPTParam n × List (MultiBCSid n × List Bool)) × MultiDSFullNetQ n

private theorem oppt_multiDSWordSim_netBranch (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam n) (encMultiBCRawTable n)) (multiDSFullNetPort n).query)
      (encProd encBits encBits)
      (fun x : MultiDSSimNetIn n =>
        let p := x.1.1
        let raw := x.1.2
        let nq := x.2
        if multiDSNetQFits p.corrupted (cap p.secParam) (msgCap p.secParam) nq = true then
          let k := (multiDSFullNetQEquiv n nq).1
          let iq := (multiDSFullNetQEquiv n nq).2
          let sd := k.sender
          let sw := (raw.lookup k).elim
            ((dsSimSubCodec n t p.corrupted sd).enc (multiDSSimInitSession p.corrupted))
            fun w => w
          (fun res : List Bool × List Bool =>
            (res.1, encMultiBCRawTable n (upsertAssoc k res.2 raw))) <$>
            ProbOracleComp.simulate
              (multiDSWordOracleHandler n (msgCap p.secParam) p.replyBound k)
              (wordHandle (dsWordSim n sd t) (WordInterface.net (broadcastRoutedNetPort n))
                (WordInterface.net (dsRoutedNetPort n)) (dsSimSubCert n t sd).codec
                ⟨0, 2 * p.replyBound + 3 * n + 6, p.corrupted⟩
                ((), (dsRoutedNetPort n).query (.inr iq)) sw)
        else
          pure ((multiDSRoutedNetPort n).reply (.inr (multiDSNetReject nq)),
            encMultiBCRawTable n raw)) := by
  let eP := encPPTParam n
  let eIn := encProd (encMultiDSSimCtx n) (multiDSFullNetPort n).query
  let eOut := encProd encBits encBits
  have hf := fst (encMultiDSSimCtx n) (multiDSFullNetPort n).query
  have hnq := snd (encMultiDSSimCtx n) (multiDSFullNetPort n).query
  have hκ := (by realize_ppt : ComputableInPolyTime PPTParam.secParam eP encUnary).comp hf.fst'
  have hb := (by realize_ppt : ComputableInPolyTime PPTParam.replyBound eP encUnary).comp hf.fst'
  have hC := (by realize_ppt :
    ComputableInPolyTime PPTParam.corrupted eP (encFinite _)).comp hf.fst'
  have hp' := (by realize_ppt : ComputableInPolyTime (fun p : PPTParam n =>
    (⟨0, 2 * p.replyBound + 3 * n + 6, p.corrupted⟩ : PPTParam n)) eP eP).comp hf.fst'
  have hkiq := (computable_multiDSFullNetQEquiv n).comp hnq
  have hqw := ((sumInr (broadcastPartyPort n .bits).query (dsFullNetPort n).query).comp
    hkiq.snd').encoding_comp
  have hlk := listLookup_with hf.snd' hkiq.fst'
  have hhand := oppt_multiDSWordOracleHandler (hmsgCap.comp hκ) hb hkiq.fst'
  have hrun := IsOraclePPTOn.finite_cases (computable_multiBCSid_sender hkiq.fst') fun sd =>
    let hinit := (of_finite (encIn := encFinite (Finset (Fin n))) (encOut := encBits)
      fun C => (dsSimSubCodec n t C sd).enc (multiDSSimInitSession C)).comp hC
    let hsw := hlk.optionElimWithInput (body := fun _ w => w) hinit (snd eIn encBits)
    (dsSimSubCert n t sd).handle.isOraclePPTOn_simulate
      (operationEncoding := encFinite (WordInterface.net (broadcastRoutedNetPort n)).Channel)
      (handler := fun (x : MultiDSSimNetIn n) req => multiDSWordOracleHandler n
        (msgCap x.1.1.secParam) x.1.1.replyBound (multiDSFullNetQEquiv n x.2).1 req)
      (hp'.prod (((const (encOut := encFinite (WordInterface.net (dsRoutedNetPort n)).Channel)
        ()).prod hqw).prod hsw)) hhand
  have hpost := (snd eIn eOut).fst'.prod (upsertAssoc_with (hkiq.fst'.comp (fst eIn eOut))
    (snd eIn eOut).snd' (hf.snd'.comp (fst eIn eOut))).encoding_comp
  have hrej := (((sumInr (multiBCPartyPort n).reply (multiDSFullNetPort n).reply).comp
    ((computable_multiDSNetReject n).comp hnq)).encoding_comp.prod
    hf.snd'.encoding_comp).isOraclePPTOn
      (Operation := (WordInterface.net (multiBCNetPort n)).Channel)
  have hg := (computable_multiDSNetQFits n).comp
    ((hC.prod ((hcap.comp hκ).prod (hmsgCap.comp hκ))).prod hnq)
  exact IsOraclePPTOn.cond hg (hrun.map_with (f := fun x res =>
    (res.1, encMultiBCRawTable n (upsertAssoc (multiDSFullNetQEquiv n x.2).1 res.2 x.1.2))) hpost)
    hrej

private theorem dsSimSub_wordHandle_eq {n t : ℕ} [NeZero n] (sd : Fin n) (b : ℕ)
    (C : Finset (Fin n))
    (q : RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
    (s : DSWordSimState n) :
    wordHandle (dsWordSim n sd t) (WordInterface.net (broadcastRoutedNetPort n))
        (WordInterface.net (dsRoutedNetPort n)) (dsSimSubCert n t sd).codec
        ⟨0, b, C⟩ ((), (dsRoutedNetPort n).query q) ((dsSimSubCodec n t C sd).enc s) =
      (fun r => ((dsRoutedNetPort n).reply r.1, (dsSimSubCodec n t C sd).enc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (broadcastRoutedNetPort n)) b
          (((dsWordSim n sd t 0 C).handle q).run s) := by
  change (fun r => ((dsRoutedNetPort n).reply r.1, (dsSimSubCodec n t C sd).enc r.2)) <$>
    ProbOracleComp.lowerWith (WordInterface.net (broadcastRoutedNetPort n)) b
      (((dsWordSim n sd t 0 C).handle
        ((dsRoutedNetPort n).queryDecoder.decode ((dsRoutedNetPort n).query q))).run
        ((dsSimSubCodec n t C sd).decode ((dsSimSubCodec n t C sd).enc s))) = _
  rw [(dsRoutedNetPort n).queryDecoder.decode_enc, (dsSimSubCodec n t C sd).decode_enc]

private theorem lookup_normMultiBCRawTable_sim {n t : ℕ} [NeZero n] (C : Finset (Fin n))
    (sw : List Bool) (k : MultiBCSid n) :
    let encV : Fin n → DSWordSimState n ↪ List Bool := fun sd => (dsSimSubCodec n t C sd).enc
    ((normMultiBCRawTable (dsSimSubCodec n t C) sw).lookup k).elim
        (encV k.sender (multiDSSimInitSession C)) (fun u => u) =
      encV k.sender (multiDSSimGetSession C
        ((multiBCTableCodec (dsSimSubCodec n t C)).decode sw) k) := by
  intro encV
  rw [normMultiBCRawTable_eq_map,
    lookup_map_pair (fun (j : MultiBCSid n) s => (dsSimSubCodec n t C j.sender).enc s)]
  dsimp only [multiDSSimGetSession]
  cases ((multiBCTableCodec (dsSimSubCodec n t C)).decode sw).lookup k <;> rfl

private theorem upsert_normMultiBCRawTable_sim {n t : ℕ} [NeZero n] (C : Finset (Fin n))
    (sw : List Bool) (k : MultiBCSid n) (s : DSWordSimState n) :
    encMultiBCRawTable n (upsertAssoc k ((dsSimSubCodec n t C k.sender).enc s)
        (normMultiBCRawTable (dsSimSubCodec n t C) sw)) =
      encMultiBCTable (fun sd => (dsSimSubCodec n t C sd).enc)
        (upsertAssoc k s ((multiBCTableCodec (dsSimSubCodec n t C)).decode sw)) := by
  rw [normMultiBCRawTable_eq_map,
    ← map_pair_upsertAssoc (fun (j : MultiBCSid n) v => (dsSimSubCodec n t C j.sender).enc v)]
  exact (encMultiBCTable_eq_raw (fun sd => (dsSimSubCodec n t C sd).enc) _).symm

private theorem multiDSWordSimCert_handle (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n)
        (encFinite (WordInterface.net (multiDSRoutedNetPort n)).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (multiDSWordSim n t cap msgCap)
        (WordInterface.net (multiBCNetPort n)) (WordInterface.net (multiDSRoutedNetPort n))
        (multiDSSimCodec n t cap msgCap) x.1 x.2.1 x.2.2) := by
  let eRest := encProd
    (encProd (encFinite (WordInterface.net (multiDSRoutedNetPort n)).Channel) encBits) encBits
  have hp := fst (encPPTParam n) eRest
  have hrest := snd (encPPTParam n) eRest
  have hraw := (computable_multiBCTable_normRaw (dsSimSubCodec n t ·.corrupted)
    (computable_dsSimSub_entryNorm n t)).comp (hp.prod hrest.snd')
  have hL : IsOraclePPTOn (Operation := (WordInterface.net (multiBCNetPort n)).Channel)
      (encProd (encMultiDSSimCtx n) (multiBCPartyPort n).query) (encProd encBits encBits)
      (fun a => pure ((multiDSRoutedNetPort n).reply (.inl none),
        encMultiBCRawTable n a.1.2)) := by realize_ppt
  have hprep := (hp.prod hraw).prod
    ((multiDSRoutedNetPort n).queryDecoder.computableInPolyTime.comp hrest.fst'.snd')
  refine ((IsOraclePPTOn.sumElimSnd hL (oppt_multiDSWordSim_netBranch n t hcap hmsgCap)).preprocess
    hprep).of_eq fun ⟨p, ⟨_, w⟩, sw⟩ => ?_
  let tbl := (multiBCTableCodec (dsSimSubCodec n t p.corrupted)).decode sw
  let encV := fun sd => (dsSimSubCodec n t p.corrupted sd).enc
  have hrawEq : encMultiBCRawTable n (normMultiBCRawTable (dsSimSubCodec n t p.corrupted) sw) =
      encMultiBCTable encV tbl := by rw [normMultiBCRawTable_eq_map, encMultiBCTable_eq_raw]
  let g : MultiDSRealR n × MultiDSWordSimState n → List Bool × List Bool :=
    fun r => ((multiDSRoutedNetPort n).reply r.1, encMultiBCTable encV r.2)
  dsimp only [Function.comp_apply]
  change Sum.elim _ _ ((multiDSRoutedNetPort n).queryDecoder.decode w) =
    g <$> ProbOracleComp.lowerWith (WordInterface.net (multiBCNetPort n)) p.replyBound
      (((multiDSWordSim n t cap msgCap p.secParam p.corrupted).handle
        ((multiDSRoutedNetPort n).queryDecoder.decode w)).run tbl)
  cases (multiDSRoutedNetPort n).queryDecoder.decode w with
  | inl _ => simp only [Sum.elim_inl, multiDSWordSim, StateT.run, ProbOracleComp.lowerWith_pure,
      map_pure, g, hrawEq]
  | inr nq =>
    dsimp only [Sum.elim_inr, multiDSWordSim, StateT.run]
    by_cases hg : multiDSNetQFits p.corrupted (cap p.secParam) (msgCap p.secParam) nq = true
    · rw [ite_eq_left hg, ite_eq_left hg, lookup_normMultiBCRawTable_sim, dsSimSub_wordHandle_eq,
        ProbOracleComp.simulate_map, Functor.map_map, simulate_multiDSWordOracleHandler_eq
          (by linarith [Nat.min_le_right (msgCap p.secParam) p.replyBound])]
      refine Eq.trans ?_ ((congrArg (g <$> ·) (ProbOracleComp.simulate_map _ _ _)).trans
        (Functor.map_map _ g _)).symm
      exact congrArg (· <$> _) (funext fun r : MultiDSRealR n × DSWordSimState n =>
        Prod.ext rfl (upsert_normMultiBCRawTable_sim p.corrupted sw _ r.2))
    · simp only [ite_eq_right hg, ProbOracleComp.lowerWith_pure, map_pure, g, hrawEq]

end CertHandle

private theorem multiDSWordSim_growth_poly_of (n t : ℕ) [NeZero n] {B : PPTParam n → ℕ}
    (hB : ComputableInPolyTime (fun x : PPTParam n × List Bool => B x.1)
      (encProd (encPPTParam n) encBits) encUnary) :
    PolyBounded (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => multiDSSimGrowthConst n t *
        (((multiDSRoutedNetPort n).query
          ((multiDSRoutedNetPort n).queryDecoder.decode pair.2)).length + B pair.1 + 1)) :=
  (PolyBounded.const _).mul
    ((((multiDSRoutedNetPort n).queryDecoder.computableInPolyTime.polyBounded_length.comp
        (g := Prod.snd) (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length).add
      (hB.polyBounded_length.mono fun _ => by simp [encUnary_apply])).add (.const 1))

private theorem multiDSWordSimCert_growth_poly (n t : ℕ) [NeZero n] :
    PolyBounded (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => multiDSSimGrowthConst n t *
        (((multiDSRoutedNetPort n).query
          ((multiDSRoutedNetPort n).queryDecoder.decode pair.2)).length +
          pair.1.replyBound + 1)) :=
  multiDSWordSim_growth_poly_of n t (by realize_ppt)

private theorem multiDSWordSimCert_preserve_of_le {n t : ℕ} [NeZero n] {cap msgCap : ℕ → ℕ}
    (p : PPTParam n) (req : (WordInterface.net (multiDSRoutedNetPort n)).Channel × List Bool)
    (s : (multiDSWordSim n t cap msgCap p.secParam p.corrupted).State)
    (res : List Bool × List Bool) {M : ℕ}
    (hM : min (msgCap p.secParam) p.replyBound ≤ M)
    (hres : res ∈ OracleComp.support (wordHandle (multiDSWordSim n t cap msgCap)
      (WordInterface.net (multiBCNetPort n)) (WordInterface.net (multiDSRoutedNetPort n))
      (multiDSSimCodec n t cap msgCap) p req
      ((multiDSSimCodec n t cap msgCap p.secParam p.corrupted).enc s))) :
    res.2.length ≤ ((multiDSSimCodec n t cap msgCap p.secParam p.corrupted).enc s).length +
      multiDSSimGrowthConst n t *
        (((multiDSRoutedNetPort n).query
          ((multiDSRoutedNetPort n).queryDecoder.decode req.2)).length + M + 1) := by
  rw [wordHandle, (multiDSSimCodec n t cap msgCap p.secParam p.corrupted).decode_enc] at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  exact (length_multiDSWordSim_handle_le cap msgCap p _ s y hy).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_left hM _) 1)) _)

private noncomputable def multiDSWordSimCert (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    PPTCertificate (multiDSWordSim n t cap msgCap)
      (WordInterface.net (multiBCNetPort n)) (WordInterface.net (multiDSRoutedNetPort n)) :=
  { codec := multiDSSimCodec n t cap msgCap
    init :=
      (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits) []).isPPTOn.congr
        fun p => congrArg ProbComp.eval (map_pure (f := ProbComp)
          (multiDSSimCodec n t cap msgCap p.secParam p.corrupted).enc
          ([] : MultiDSWordSimState n)).symm
    handle := multiDSWordSimCert_handle n t hcap hmsgCap
    normalize := computable_multiBCTable_normalize
      (fun p : PPTParam n => dsSimSubCodec n t p.corrupted) (computable_dsSimSub_entryNorm n t)
    growth := fun p w => multiDSSimGrowthConst n t *
      (((multiDSRoutedNetPort n).query ((multiDSRoutedNetPort n).queryDecoder.decode w)).length +
        p.replyBound + 1)
    growth_poly := multiDSWordSimCert_growth_poly n t
    preserve := fun p req s res hres =>
      multiDSWordSimCert_preserve_of_le p req s res (Nat.min_le_right _ _) hres }

/-- For every fixed `n ≥ 1`, `t : ℕ`, and polynomial-time computable `cap, msgCap : ℕ → ℕ` (from
unary `κ` to binary `encNat`), `multiDSWordSim n t cap msgCap` is uniform strict PPT over
`(multiBCNetPort n, multiDSRoutedNetPort n)` in this library's static-corruption word-port UC model.
(The implicit constant is exponential in `n * (t + 2)`, inherited from `dsGrowthConst`; not ITM UC
[Canetti2020].) -/
theorem multiDSWordSim_isPPT (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    (multiDSWordSim n t cap msgCap).IsPPT (multiBCNetPort n) (multiDSRoutedNetPort n) :=
  ⟨multiDSWordSimCert n t hcap hmsgCap⟩

/-- `multiDSWordSim n t cap msgCap` admits a `PPTCertificate` with linear per-step reply-length and
state-growth bounds for each fixed `(n, t)` with `n ≥ 1`: every exported reply exceeds the current
encoded state by at most `cR * (|request| + 1)` bits, and every next encoded state exceeds the
current encoded state by at most `cS * (|request| + min (msgCap p.secParam) p.replyBound + 1)`
bits. -/
theorem multiDSWordSim_exists_stepBound (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    ∃ (cR cS : ℕ) (cert : PPTCertificate (multiDSWordSim n t cap msgCap)
        (WordInterface.net (multiBCNetPort n)) (WordInterface.net (multiDSRoutedNetPort n))),
      ∀ (p : PPTParam n)
        (q : RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (s : MultiDSWordSimState n)
        (y : RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)) ×
          MultiDSWordSimState n),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.net (multiBCNetPort n)) p.replyBound
          (((multiDSWordSim n t cap msgCap p.secParam p.corrupted).handle q).run s)) →
        ((multiDSRoutedNetPort n).reply y.1).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              cR * (((multiDSRoutedNetPort n).query q).length + 1) ∧
          ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              cS * (((multiDSRoutedNetPort n).query q).length +
                min (msgCap p.secParam) p.replyBound + 1) :=
  ⟨multiDSSimReplyConst n t, multiDSSimGrowthConst n t, multiDSWordSimCert n t hcap hmsgCap,
    length_multiDSWordSim_handle_le cap msgCap⟩

/-- Whenever `msgCap` is additionally `PolynomiallyBounded`, `multiDSWordSim n t cap msgCap` is
`SteadyAdversaryAdmissible` over `(multiBCNetPort n, multiDSRoutedNetPort n)`: its additive state
growth is independent of `PPTParam.replyBound` and its per-activation outgoing
`WordInterface.requestCost` is bounded by a uniform polynomial-time unary function of `(p, req)`
(fixed `(n, t)`, `n ≥ 1`; `#1212`, `#5293`). -/
theorem steadyAdversaryAdmissible_multiDSWordSim (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hmsgPoly : PolynomiallyBounded msgCap) :
    SteadyAdversaryAdmissible (multiBCNetPort n) (multiDSRoutedNetPort n)
      (multiDSWordSim n t cap msgCap) := by
  obtain ⟨a, d, had⟩ := polynomiallyBounded_iff_le.mp hmsgPoly
  let port := multiDSRoutedNetPort n
  let capB (p : PPTParam n) : ℕ := a * (p.secParam + 1) ^ d
  have hcapB : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => capB x.1) (encProd (encPPTParam n) encBits) encUnary := by
    have hκ : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam + 1)
        (encProd (encPPTParam n) encBits) encUnary := by realize_ppt
    exact ComputableInPolyTime.unary_mul' (.const a)
      ((ComputableInPolyTime.unary_pow d).comp hκ)
  have hqLen : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (port.query (port.queryDecoder.decode x.2)).length)
      (encProd (encPPTParam n) encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp
      (port.queryDecoder.computableInPolyTime.encoding_comp.comp (.snd _ _))
  refine ⟨⟨{ multiDSWordSimCert n t hcap hmsgCap with
      growth := fun p w => multiDSSimGrowthConst n t *
        ((port.query (port.queryDecoder.decode w)).length + capB p + 1)
      growth_poly := multiDSWordSim_growth_poly_of n t hcapB
      preserve := fun p req s res hres => multiDSWordSimCert_preserve_of_le p req s res
        ((Nat.min_le_left _ _).trans (had p.secParam)) hres },
    fun _ _ _ => le_rfl⟩,
    fun p req => 2 * ((port.query (port.queryDecoder.decode req)).length + capB p + n + 6),
    ComputableInPolyTime.unary_mul' (.const 2)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hqLen hcapB) (.const n))
        (.const 6)),
    fun p req s => (isCostBounded_multiDSWordSim n t cap msgCap p.secParam p.corrupted
      (port.queryDecoder.decode req) s).mono (by
        have hle := had p.secParam
        dsimp only [capB, port]
        omega)⟩

/-- Composing `multiDSWordSim n t cap msgCap` with any `SteadyAdversaryAdmissible` real-world
adversary `A` yields a uniform strict-PPT ideal-world adversary
`compSim (multiDSWordSim n t cap msgCap) A` over `(multiBCNetPort n, control)` (fixed `(n, t)`,
`n ≥ 1`; `#5293`). -/
theorem isPPT_compSim_multiDSWordSim (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (multiDSRoutedNetPort n) control A) :
    (compSim (multiDSWordSim n t cap msgCap) A).IsPPT (multiBCNetPort n) control :=
  hA.isPPT_compSim (multiDSWordSim_isPPT n t hcap hmsgCap)

/-! ### Computational UC profiles -/

/-- Library construction (no cited definition): real-world computational UC profile for
`multiDSWordProtocol n (n - 1) cap msgCap` over control port `control` (`#1212`, `#5293`). Uses
`multiDSRoutedNetPort n`, restricts adversaries to `SteadyAdversaryAdmissible`, and imposes no extra
condition on static corruption sets or strict-PPT environments. -/
@[expose] def multiDSWordSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R where
  network := multiDSRoutedNetPort n
  adversary A := SteadyAdversaryAdmissible (multiDSRoutedNetPort n) control A
  tester _ _ _ := True

/-- Library construction (no cited definition): threshold-`t` real-world computational UC profile
for `multiDSWordProtocol n t cap msgCap` over control port `control` (`#1212`, `#5293`). Shares the
network port and `SteadyAdversaryAdmissible` adversary condition of `multiDSWordSource n control`,
and restricts static corruption sets to `C.card ≤ t ∨ C = Finset.univ`. -/
@[expose] def multiDSWordThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R :=
  { multiDSWordSource n control with tester := fun _ C _ => C.card ≤ t ∨ C = Finset.univ }

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fMultiBCWord n cap msgCap).toProtocol` at `multiBCNetPort n`, imposing no condition beyond strict
PPT and carrying no `ExecCap` bound (`#1212`, `#10521`). -/
@[expose] def multiDSWordTarget (n : ℕ) [NeZero n] (Q R : Type) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R :=
  Computational.Profile.all (multiBCNetPort n)

/-- Concrete `Computational.RuntimeBudget`-indexed form of `multiDSWordSource n control` with
reply-cap floor `0` (`#11047`, `#1212`). -/
@[expose] def multiDSWordRuntimeSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSWordSource n control) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget`-indexed form of `multiDSWordThresholdSource n t control`
with reply-cap floor `0` (`#11047`, `#1212`). -/
@[expose] def multiDSWordThresholdRuntimeSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSWordThresholdSource n t control) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget`-indexed form of `multiDSWordTarget n Q R` over control
port `control` with reply-cap floor `0` (`#11047`, `#1212`). -/
@[expose] def multiDSWordRuntimeTarget (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSWordTarget n Q R) (fun _ => 0)

/-- `dummyAdversary` satisfies `multiDSWordSource` (and definitionally `multiDSWordThresholdSource`)
eligibility over `multiDSRoutedNetPort n`. -/
theorem multiDSWordSource_eligible_dummy (n : ℕ) [NeZero n] :
    (multiDSWordSource n (multiDSRoutedNetPort n)).Eligible (multiDSRoutedNetPort n)
      (dummyAdversary n
        (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiDSRoutedNetPort n),
    steadyAdversaryAdmissible_dummy n (multiDSRoutedNetPort n)⟩

/-! ### Arbitrary-threshold `t` concrete and asymptotic strict-PPT UC emulation steps -/

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, t)` over the local ideal `fMultiSyncSigWord` hybrid without the two-value relay cap or `O(n²)`
communication bound of [DolevStrong1983] Theorem 3; restricts general adversaries to
`SteadyAdversaryAdmissible`, `#5293`; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`;
static-corruption pull-based word-port model, not ITM UC [Canetti2020]):
`Computational.ConcreteWitness` pairing any `multiDSWordThresholdSource`-eligible adversary `A` with
`compSim (multiDSWordSim n t cap msgCap) A` for `multiDSWordProtocol n t cap msgCap` targeting
`(fMultiBCWord n cap msgCap).toProtocol` on all static corruption sets with
`C.card ≤ t ∨ C = Finset.univ`, with identity budget map and exact error `0`. -/
theorem multiDSWord_concreteWitness_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSWordThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (multiDSWordThresholdRuntimeSource n t control) (multiDSWordRuntimeTarget n control)
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      A (compSim (multiDSWordSim n t cap msgCap) A) (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_multiDSWordSim n t hcap hmsgCap hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ C Z draw h := by
    have hs : Computational.sampled (exec (multiDSWordProtocol n t cap msgCap) A C Z) draw κ =
        Computational.sampled (exec (fMultiBCWord n cap msgCap).toProtocol
          (compSim (multiDSWordSim n t cap msgCap) A) C Z) draw κ :=
      congrArg (PMF.bind (draw κ).eval)
        (funext fun z => eval_exec_multiDSWordProtocol_eq_ideal_adv t cap msgCap A C h.1 Z κ z)
    rw [hs, Game.advantage_self]

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, t)` over local ideal `fMultiSyncSigWord`; static corruption; `SteadyAdversaryAdmissible`,
`#5293`; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`; not ITM UC [Canetti2020]):
`Computational.ConcreteEmulates` of `(fMultiBCWord n cap msgCap).toProtocol` by
`multiDSWordProtocol n t cap msgCap` for arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`)
over any control port `control`, with identity budget map and exact error `0`. -/
theorem multiDSWord_concreteEmulates_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiDSWordThresholdRuntimeSource n t control) (multiDSWordRuntimeTarget n control)
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim (multiDSWordSim n t cap msgCap) _,
    multiDSWord_concreteWitness_of_card_le n t hcap hmsgCap control hA⟩

/-- Intermediate step toward `#1212` (fixed `(n, t)` over local ideal `fMultiSyncSigWord`; static
corruption; `dummyAdversary` only; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`; not ITM
UC [Canetti2020]): designated uniform strict-PPT `Computational.Witness` pairing `dummyAdversary`
directly with `multiDSWordSim n t cap msgCap` for arbitrary threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`), with no `SteadyAdversaryAdmissible` premise. -/
theorem multiDSWordDummyWitness_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (multiBCPartyPort n) (multiDSRoutedNetPort n)
      (multiDSWordThresholdSource n t (multiDSRoutedNetPort n))
      (multiDSWordTarget n
        (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n _ _) (multiDSWordSim n t cap msgCap) where
  eligible := ⟨multiDSWordSim_isPPT n t hcap hmsgCap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h := Computational.Close.of_eval_eq
    (eval_exec_multiDSWordProtocol_eq_ideal t cap msgCap C h.2 Z)

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, t)` over local ideal `fMultiSyncSigWord`; static corruption; `SteadyAdversaryAdmissible`,
`#5293`; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`; not ITM UC [Canetti2020]):
designated uniform strict-PPT `Computational.Witness` pairing any
`multiDSWordThresholdSource`-eligible adversary `A` with `compSim (multiDSWordSim n t cap msgCap) A`
for arbitrary threshold `t`, derived from `multiDSWord_concreteWitness_of_card_le` via
`Computational.ConcreteWitness.toWitness_runtime`. -/
theorem multiDSWordWitness_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSWordThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiBCPartyPort n) control
      (multiDSWordThresholdSource n t control) (multiDSWordTarget n Q R)
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      A (compSim (multiDSWordSim n t cap msgCap) A) :=
  (multiDSWord_concreteWitness_of_card_le n t hcap hmsgCap control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, t)` over local ideal `fMultiSyncSigWord` without the two-value relay cap or `O(n²)`
communication bound of [DolevStrong1983] Theorem 3; static corruption; `SteadyAdversaryAdmissible`,
`#5293`; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`; not ITM UC [Canetti2020]):
uniform strict-PPT `Computational.EmulatesOn` of `(fMultiBCWord n cap msgCap).toProtocol` by
`multiDSWordProtocol n t cap msgCap` for arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`)
over any control port `control`, derived from `multiDSWord_concreteEmulates_of_card_le` via
`Computational.ConcreteEmulates.toEmulatesOn_runtime`. -/
theorem multiDSWord_emulatesOn_admissible_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiBCPartyPort n) control
      (multiDSWordThresholdSource n t control) (multiDSWordTarget n Q R)
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol :=
  (multiDSWord_concreteEmulates_of_card_le n t hcap hmsgCap control).toEmulatesOn_runtime
    (.const 0) fun _ _ => negligible_zero

/-! ### Dishonest-majority (`t = n - 1`) concrete and asymptotic strict-PPT UC emulation steps -/

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`n ≥ 1`, `t = n - 1` (`n` rounds) over local ideal `fMultiSyncSigWord` without the two-value relay
cap or `O(n²)` communication bound of [DolevStrong1983] Theorem 3; static corruption;
`SteadyAdversaryAdmissible`, `#5293`; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`; not
ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) `Computational.ConcreteWitness` pairing any
`multiDSWordSource`-eligible adversary `A` with `compSim (multiDSWordSim n (n - 1) cap msgCap) A`
across **all** static corruption sets `C : Finset (Fin n)`, with identity budget map and exact
error `0`. -/
theorem multiDSWord_concreteWitness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSWordSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (multiDSWordRuntimeSource n control) (multiDSWordRuntimeTarget n control)
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      A (compSim (multiDSWordSim n (n - 1) cap msgCap) A) (fun _ b => b) (fun _ _ => 0) :=
  (multiDSWord_concreteWitness_of_card_le n (n - 1) hcap hmsgCap control hA).mono
    (fun _ b => b) (fun _ b => b) (fun _ _ => 0) id
    (fun _ _ C _ _ h => ⟨card_le_pred_or_eq_univ C, h.2⟩)
    (fun _ _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`n ≥ 1`, `t = n - 1` (`n` rounds) over local ideal `fMultiSyncSigWord`; static corruption;
`SteadyAdversaryAdmissible`, `#5293`; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`; not
ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) `Computational.ConcreteEmulates` of
`(fMultiBCWord n cap msgCap).toProtocol` by `multiDSWordProtocol n (n - 1) cap msgCap` across all
static corruption sets `C : Finset (Fin n)`, with identity budget map and exact error `0`. -/
theorem multiDSWord_concreteEmulates (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiDSWordRuntimeSource n control) (multiDSWordRuntimeTarget n control)
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim (multiDSWordSim n (n - 1) cap msgCap) _,
    multiDSWord_concreteWitness n hcap hmsgCap control hA⟩

/-- Intermediate step toward `#1212` (fixed `n ≥ 1`, `t = n - 1` (`n` rounds) over local ideal
`fMultiSyncSigWord`; static corruption; `dummyAdversary` only; uncapped `multiDSWordTarget` without
`ExecCap`, `#10521`; not ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) designated uniform
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`multiDSWordSim n (n - 1) cap msgCap` across all static corruption sets `C : Finset (Fin n)`, with
no `SteadyAdversaryAdmissible` premise. -/
theorem multiDSWordDummyWitness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (multiBCPartyPort n) (multiDSRoutedNetPort n)
      (multiDSWordSource n (multiDSRoutedNetPort n))
      (multiDSWordTarget n
        (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n _ _) (multiDSWordSim n (n - 1) cap msgCap) :=
  (multiDSWordDummyWitness_of_card_le n (n - 1) hcap hmsgCap).mono id
    (fun C _ h => ⟨h.1, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`n ≥ 1`, `t = n - 1` (`n` rounds) over local ideal `fMultiSyncSigWord`; static corruption;
`SteadyAdversaryAdmissible`, `#5293`; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`; not
ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) designated uniform strict-PPT
`Computational.Witness` pairing any `multiDSWordSource`-eligible adversary `A` with
`compSim (multiDSWordSim n (n - 1) cap msgCap) A` across all static corruption sets
`C : Finset (Fin n)`, derived from `multiDSWord_concreteWitness` via
`Computational.ConcreteWitness.toWitness_runtime`. -/
theorem multiDSWordWitness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSWordSource n control).Eligible control A) :
    Computational.Witness (multiBCPartyPort n) control
      (multiDSWordSource n control) (multiDSWordTarget n Q R)
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      A (compSim (multiDSWordSim n (n - 1) cap msgCap) A) :=
  (multiDSWord_concreteWitness n hcap hmsgCap control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`n ≥ 1`, `t = n - 1` (`n` rounds) over local ideal `fMultiSyncSigWord` without the two-value relay
cap or `O(n²)` communication bound of [DolevStrong1983] Theorem 3; static corruption;
`SteadyAdversaryAdmissible`, `#5293`; uncapped `multiDSWordTarget` without `ExecCap`, `#10521`; not
ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) uniform strict-PPT
`Computational.EmulatesOn` of `(fMultiBCWord n cap msgCap).toProtocol` by
`multiDSWordProtocol n (n - 1) cap msgCap` across all static corruption sets `C : Finset (Fin n)`
over any control port `control`, with zero computational hardness assumptions. Derived from
`multiDSWord_concreteEmulates` via `Computational.ConcreteEmulates.toEmulatesOn_runtime`. -/
theorem multiDSWord_emulatesOn_admissible (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiBCPartyPort n) control
      (multiDSWordSource n control) (multiDSWordTarget n Q R)
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol :=
  (multiDSWord_concreteEmulates n hcap hmsgCap control).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_zero

end Cslib.Crypto.Protocols.UC.DolevStrong

end
