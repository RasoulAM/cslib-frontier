/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMA
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMARealize.Internal.SimPolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordRealize
import CslibFrontier.Crypto.Protocols.UC.PPT.ReserveCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Strict-PPT Certificate for the Multi-Session EUF-CMA Dolev–Strong Simulator

Intermediate step toward `#1212`, advancing `#10521`. Certifies the composed straight-line
multi-session simulator `multiDSWordSimOfEUFCMA S n t cap msgCap` (from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordOfEUFCMA.lean`) as uniform
strict PPT over `(multiBCNetPort n, multiDSSigRoutedNetPort n)` for every fixed `n ≥ 1`, `t : ℕ`,
stateless `WordSignatureScheme` `S`, and polynomial-time computable `cap, msgCap : ℕ → ℕ` (unary
`κ` to binary `encNat`; no `PolynomiallyBounded` and no `S.EUFCMA` required), together with
`compSim` closure under `SteadyAdversaryAdmissible` (`#5293`).

Because `multiSyncSigSim` verifies and forwards every buffered injection of a session during a
single `advanceRound` activation, it is not `SteadyAdversaryAdmissible`, so
`isPPT_compSim_multiDSWordSim` does not apply. Furthermore, `dsWordSimOfEUFCMA_isPPT` cannot be
called as a black box because its internal `PPTCertificate` codec is opaque and cannot assemble a
fresh session from the shared key table and a runtime `MultiBCSid n` key, and `multiDSWordSim`
gates `inject` calls by `msgCap`.

## Proof structure

The proof is split across two privately imported internal submodules under
`MultiWordOfEUFCMARealize/Internal/` and assembled here into `PPTCertificate`:

* **Two-table excess-padded codec without an off-support `2 ^ L` key guard (`SimPotential`).**
  Unlike single-session `OfEUFCMARealize.lean`, `MultiSyncSigSimState.keys` has type
  `SyncSigBoundedKeys S n κ`, so every stored honest key word has length at most
  `syncSigKeyBound S κ` even on unreachable states (the decoder resets oversized words to `[]`).
  Each active session key `k` in the deduplicated union of the `multiSyncSigSim` and
  `multiDSWordSim` association lists carries a per-session potential
  `F ^ syncNetStepsLeft (t + 1) net * base` (with `F` depending only on `(n, t)`), directly wrapping
  `encSyncNetState` and the public `encDSWordState`, plus a per-message signing-weight potential
  charged at `inject` and a round-`0` sender-outbox reserve. Only the excess over the framed raw
  entry lengths is summed in unary, so in-place `upsertAssoc` on a single key `k` cancels the old
  and new raw entry lengths even on unreachable tables with mismatched or duplicate keys.
* **Handler certification via `keyTaggedWordSig` (`SimPolyTime`).** On admitted `multiSyncSigSim`
  network queries, the handler tags the shared keys, session `SyncNetState`, and query with `k`,
  invokes `isOraclePPTOn_syncSigSim_handle (keyTaggedWordSig S (m + 1))`, and interprets its
  `SyncSigIdealQ` calls via `IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth` against
  a pure `msgCap`-gated single-session `DSWordState` machine tracking a `Bool` touched flag (so
  zero-query activations leave absent `multiDSWordSim` sessions untouched). Replies are untagged by
  `untagSyncSigFullNetR` and shadow public keys by decoding `tagSyncSigMsg`. On `stepParty`, the
  `dsWordSim` branches are certified directly over `encDSWordState` with `multiDSLiftSimQuery`'s
  `msgCap` gating.

## Scope and model boundary

All theorems live in this library's fixed-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (no equivalence with interactive Turing machine UC [Canetti2020] is claimed;
protocol adapted from [DolevStrong1983], §4, Theorem 3, pp. 662–663). `n ≥ 1` and `t : ℕ` are fixed
constants (except `isQueryBounded_multiDSWordSimOfEUFCMA`, which holds for every `n : ℕ`); the
implicit padding factor is exponential in `n * (t + 1)` on top of `dsGrowthConst n t`. No `S.EUFCMA`
is assumed. `multiDSWordSimOfEUFCMA_isPPT` and `isPPT_compSim_multiDSWordSimOfEUFCMA` require no
`PolynomiallyBounded` on `cap` or `msgCap`; `steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA`
assumes `PolynomiallyBounded msgCap`, and `multiDSWordProtocolOfEUFCMA_isPPT` assumes a constant
payload-cap bound `∀ κ, msgCap κ ≤ M` (so the set of valid signature chains is finite).
`Computational.ExecCap` and `Computational.EmulatesOn` are proved in the companion module
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordOfEUFCMAExecCut.lean`.
`ComputableInPolyTime.of_finite` is used only on fixed finite types (`Finset (Fin n)`,
`Fin n × Finset (Fin n)`), and `finite_cases` only on `Fin n`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordSimOfEUFCMA_isPPT`: uniform strict-PPT
  certificate for `multiDSWordSimOfEUFCMA S n t cap msgCap`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_compSim_multiDSWordSimOfEUFCMA`: strict-PPT closure
  of `compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A` for any `SteadyAdversaryAdmissible`
  adversary `A`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isQueryBounded_multiDSWordSimOfEUFCMA`: every activation
  of `multiDSWordSimOfEUFCMA` makes at most two external calls (private coins uncharged).
* `Cslib.Crypto.Protocols.UC.DolevStrong.steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA`:
  steadiness of `multiDSWordSimOfEUFCMA` when `msgCap` is polynomially bounded.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordProtocolOfEUFCMA_isPPT`: uniform strict-PPT
  certificate for `multiDSWordProtocolOfEUFCMA` when `msgCap` is bounded by a constant.

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3, pp. 662–663.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open MultiWordOfEUFCMA.Internal

private theorem oppt_mSim_handle {m t cS dS : ℕ} (S : WordSignatureScheme) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam (m + 1))
        (encFinite (WordInterface.net (multiDSSigRoutedNetPort (m + 1))).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (multiDSWordSimOfEUFCMA S (m + 1) t cap msgCap)
        (mIdealIface (m + 1)) (WordInterface.net (multiDSSigRoutedNetPort (m + 1)))
        (mJointCodec S t cS dS cap msgCap) x.1 x.2.1 x.2.2) := by
  let eR := encProd (encProd (encFinite Unit) encBits) encBits
  let eCall := encProd (encPPTParam (m + 1)) eR
  let eO := encProd encBits (encMJointParts m)
  have hp : ComputableInPolyTime Prod.fst eCall (encPPTParam (m + 1)) := by realize_ppt
  have hr := ComputableInPolyTime.snd (encPPTParam (m + 1)) eR
  have hctx := encMJointCtx_mk_polyTime m hp ((cpt_mJointUnpack S m t).comp (hp.prod hr.snd'))
  have hq := (multiDSSigRoutedNetPort (m + 1)).queryDecoder.computableInPolyTime.comp hr.fst'.snd'
  have hrun := (oppt_mSim_raw (t := t) S hcap hmsgCap).preprocess (hctx.prod hq)
  have hpk := (cpt_mJointPack S m t cS dS).comp
    (encMJointCtx_mk_polyTime m (hp.comp (.fst eCall eO)) (ComputableInPolyTime.snd eCall eO).snd')
  let pack (x : PPTParam (m + 1) × (Unit × List Bool) × List Bool)
      (o : List Bool × MJointParts m) :=
    (o.1, mJointPack S t cS dS x.1.secParam x.1.corrupted o.2)
  have hpost : ComputableInPolyTime (fun z => pack z.1 z.2)
      (encProd eCall eO) (encProd encBits encBits) :=
    (ComputableInPolyTime.snd eCall eO).fst'.prod hpk
  refine (hrun.map_with (f := pack) hpost).congr fun ⟨p, ⟨(), reqW⟩, sw⟩ _ o sO => ?_
  dsimp only [Function.comp_apply, wordHandle, mJointCodec]
  rw [mJointUnpack_eq_partsOf, ProbOracleComp.runWith_map, runWith_mSimRawProg_eq,
    ← ProbOracleComp.runWith_map]
  exact congrArg (ProbOracleComp.runWith o · sO) (Functor.map_map _ _ _)

/-- For every stateless `WordSignatureScheme` `S`, fixed `n ≥ 1`, `t : ℕ`, and polynomial-time
computable `cap, msgCap : ℕ → ℕ` (unary `κ` to binary `encNat`; no `PolynomiallyBounded` and no
`S.EUFCMA` required), the composed straight-line simulator `multiDSWordSimOfEUFCMA S n t cap msgCap`
is uniform strict PPT over `(multiBCNetPort n, multiDSSigRoutedNetPort n)` (`#1212`). The implicit
padding constant is exponential in `n * (t + 1)` on top of `dsGrowthConst n t`. -/
theorem multiDSWordSimOfEUFCMA_isPPT (S : WordSignatureScheme) (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    (multiDSWordSimOfEUFCMA S n t cap msgCap).IsPPT
      (multiBCNetPort n) (multiDSSigRoutedNetPort n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    obtain ⟨cS, dS, hsign⟩ := S.sign_ppt.length_le
    obtain ⟨cK, dK, hKeq⟩ := exists_syncSigKeyBound_eq S
    have hmk0 : ComputableInPolyTime (fun keys => (⟨keys, [], []⟩ : MJointParts m))
        (encSyncSigKeys (m + 1)) (encMJointParts m) :=
      (ComputableInPolyTime.id'.prod ((ComputableInPolyTime.const ([] : MNetTbl m)).prod
        (.const ([] : List (MultiBCSid (m + 1) × List Bool))))).of_enc_eq fun _ => rfl
    have hinit := ((isPPTOn_sampleHonestKeys S (m + 1)).preprocess
      (prepare := fun p : PPTParam (m + 1) => (p.secParam, p.corrupted)) (by realize_ppt)).map
      (hmk0.encoding_comp.prod (ComputableInPolyTime.const (encOut := encUnary) 0)).encoding_comp
    have hqP := (multiDSSigRoutedNetPort (m + 1)).polyBounded_decodeQuery (encPPTParam (m + 1))
    have hκP := (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam (m + 1) × List Bool => x.1.secParam)
      (encProd (encPPTParam (m + 1)) encBits) encUnary).polyBounded_length
    have hbP := (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam (m + 1) × List Bool => x.1.replyBound)
      (encProd (encPPTParam (m + 1)) encBits) encUnary).polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hκP hbP
    refine ⟨{
      codec := mJointCodec S t cS dS cap msgCap
      init := hinit.congr fun p => by
        dsimp only [multiDSWordSimOfEUFCMA, compSim, Machine.comp, hybridSim, hybridSimMachine,
          multiSyncSigSim, multiDSWordSim]
        rw [← keys_map_sampleHonestKeysBounded, pure_bind, bind_map_left, Functor.map_map,
          bind_pure_comp, Functor.map_map]
        rfl
      handle := oppt_mSim_handle S hcap hmsgCap
      normalize := ((cpt_mJointPack S m t cS dS).comp
        (encMJointCtx_mk_polyTime m (.fst _ _) (cpt_mJointUnpack S m t))).of_enc_eq
        fun ⟨p, sw⟩ => by
        simp only [Function.comp_apply, encBits_apply, mJointUnpack_eq_partsOf]
        rfl
      growth := mJointGrowth S m t cS dS
      growth_poly := by
        dsimp only [mJointGrowth, mSessDelta, mInitPotB, mMsgWeight]
        simp_rw [hKeq]
        growth_poly [hqP, hκP, hbP]
      preserve := mJoint_preserve hsign cap msgCap }⟩

/-- Composing `multiDSWordSimOfEUFCMA S n t cap msgCap` with any `SteadyAdversaryAdmissible`
adversary `A` yields a uniform strict-PPT ideal-world adversary over `(multiBCNetPort n, control)`
(no `S.EUFCMA` and no `PolynomiallyBounded` on `cap`/`msgCap` required; `#1212`, `#5293`). -/
theorem isPPT_compSim_multiDSWordSimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (multiDSSigRoutedNetPort n) control A) :
    (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A).IsPPT (multiBCNetPort n) control :=
  hA.isPPT_compSim (multiDSWordSimOfEUFCMA_isPPT S n t hcap hmsgCap)

/-! ### External-call bound, steadiness, and protocol strict PPT -/

private abbrev ReplyStable {ι α : Type} {I : ι → Type} (iI : WordInterface I) (b₀ : ℕ)
    (prog : ProbOracleComp I α) : Prop :=
  ∀ b, OracleComp.support (ProbOracleComp.lowerWith iI b prog) ⊆
    OracleComp.support (ProbOracleComp.lowerWith iI b₀ prog)

section ReplyStable

variable {ιI ιJ α β : Type} {I : ιI → Type} {J : ιJ → Type} {iI : WordInterface I} {b₀ : ℕ}

private theorem ReplyStable.bind {p : ProbOracleComp I α} {f : α → ProbOracleComp I β}
    (hp : ReplyStable iI b₀ p) (hf : ∀ a, ReplyStable iI b₀ (f a)) :
    ReplyStable iI b₀ (p >>= f) := fun b x hx => by
  rw [WordInterface.mem_lowerWith_bind_iff] at hx ⊢
  exact hx.imp fun a ⟨ha, hx⟩ => ⟨hp b ha, hf a b hx⟩

private theorem ReplyStable.map {p : ProbOracleComp I α} (f : α → β) (hp : ReplyStable iI b₀ p) :
    ReplyStable iI b₀ (f <$> p) := by
  rw [← bind_pure_comp]
  exact hp.bind fun _ _ => subset_rfl

private theorem ReplyStable.runFrom {M : Machine I J}
    (hM : ∀ q s, ReplyStable iI b₀ ((M.handle q).run s)) (prog : ProbOracleComp J α)
    (s : M.State) : ReplyStable iI b₀ (M.runFrom prog s) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a => exact fun _ => subset_rfl
  | sample_bind j cont ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
    exact ReplyStable.bind (fun _ => by simp) fun u => ih u s
  | query_bind q cont ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_query]
    exact (hM q s).bind fun y => ih y.1 y.2

private theorem ReplyStable.simulate {f : (q : ιJ) → ProbOracleComp I (J q)}
    (hf : ∀ q, ReplyStable iI b₀ (f q)) (prog : ProbOracleComp J α) :
    ReplyStable iI b₀ (ProbOracleComp.simulate f prog) := by
  induction prog using ProbOracleComp.induction with
  | pure a => exact fun _ => subset_rfl
  | sample_bind j cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    exact ReplyStable.bind (fun _ => by simp) ih
  | query_bind q cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    exact (hf q).bind ih

end ReplyStable

/-- Lifts an external cost bound on `multiDSWordSim`'s `stepParty` handler to
`multiDSWordSimOfEUFCMA` (private coins uncharged), since all other activations query
`fMultiBCWord` zero times. -/
theorem isCostBounded_multiDSWordSimOfEUFCMA_of_step {S : WordSignatureScheme}
    {n t : ℕ} {cap msgCap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {cost : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n) → ℕ} {g : MultiDSNetQ n → ℕ}
    (hstep : ∀ u s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (((multiDSWordSim n t cap msgCap κ C).handle (.inr (.inl u))).run s) (g u))
    (q : RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
    (s : (multiDSWordSimOfEUFCMA S n t cap msgCap κ C).State) {B : ℕ}
    (hB : ∀ u, q = .inr (.inl u) → g u ≤ B) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (((multiDSWordSimOfEUFCMA S n t cap msgCap κ C).handle q).run s) B := by
  let f : RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n) → ℕ
    | .inr (.inl u) => g u
    | _ => 0
  have hfwd r := ProbOracleComp.isCostBounded_query (spec := netSpec
    (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
    (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))) f r
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsCostBounded.run_interpret (cost := f) (fun r st => ?_) ?_ s.2)
  · rcases r with _ | (u | ⟨_, _, _⟩ | ⟨_, _⟩)
    · exact .pure _ _
    · exact hstep u st
    all_goals
      dsimp only [multiDSWordSim, StateT.run]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
      · exact .pure _ _
  · rcases q with u | (u | u)
    · exact ((OracleComp.isCostBounded_run_lift_map _).mpr (hfwd (.inl u))).mono (Nat.zero_le _)
    · exact ((OracleComp.isCostBounded_run_lift_map _).mpr (hfwd (.inr (.inl u)))).mono (hB u rfl)
    · have hz {α} (prog : ProbOracleComp (netSpec (RoutedNetQ n (MultiSyncSigIn n)
          (MultiSyncSigBackQ n)) (RoutedNetR (SyncSigOut n (List Bool))
          (SyncSigBackR n (List Bool)))) α) : OracleComp.IsCostBounded
            (Sum.elim (fun _ => 0) f) (liftSubNet (In := MultiBCInput n) (NetQ := MultiDSNetQ n)
              (Out := BroadcastOutput (List Bool)) (NetR := DSNetR) prog) 0 := by
        induction prog with
        | pure a => exact .pure _ _
        | liftBind r cont ih =>
          rcases r with j | r
          · exact .liftBind (cost := Sum.elim (fun _ => 0) f) (.inl j) _ 0 ih
          · exact .liftBind (cost := Sum.elim (fun _ => 0) f) (.inr (.inr (.inr r))) _ 0
              fun _ => ih _
      exact (hz _).mono (Nat.zero_le _)

/-- Every activation of `multiDSWordSimOfEUFCMA` makes at most two external calls to the ideal
broadcast (private coins uncharged), for every `n`, `t`, `cap`, `msgCap`, and state: only
`stepParty` activations reach `fMultiBCWord`, where `multiDSWordSim` makes at most two calls. -/
theorem isQueryBounded_multiDSWordSimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
    (s : (multiDSWordSimOfEUFCMA S n t cap msgCap κ C).State) :
    ProbOracleComp.IsQueryBounded
      (((multiDSWordSimOfEUFCMA S n t cap msgCap κ C).handle q).run s) 2 :=
  isCostBounded_multiDSWordSimOfEUFCMA_of_step (g := fun _ => 2) (fun u st => by
    have h := (multiDSWordSim_polyBounded n t cap msgCap κ C).2 (.inr (.inl u)) st
    rw [Polynomial.eval_ofNat] at h
    exact h.of_le fun | .inl _ => Nat.zero_le _ | .inr _ => le_rfl) q s fun _ _ => le_rfl

section Broadcast

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ} {M : ℕ}

private theorem replyStable_multiDSWordSim {κ : ℕ} (hM : msgCap κ ≤ M) (C q s) :
    ReplyStable (WordInterface.net (multiBCNetPort n)) (4 * M + 3 * n + 20)
      (((multiDSWordSim n t cap msgCap κ C).handle q).run s) := by
  rcases q with _ | nq
  · exact fun _ => subset_rfl
  dsimp only [multiDSWordSim, StateT.run]
  split_ifs
  case neg => exact fun _ => subset_rfl
  refine .map _ (.simulate (fun sq => ?_) _)
  rcases sq with _ | bq
  · exact fun _ => subset_rfl
  dsimp only [multiDSLiftSimQuery]
  split_ifs
  case neg => exact fun _ => subset_rfl
  intro b x hx
  rw [ProbOracleComp.lowerWith_map, OracleComp.mem_supportWith_map_iff] at hx ⊢
  obtain ⟨r, -, rfl⟩ := hx
  have hack : ((multiBCNetPort n).reply (.inr .ack)).length ≤ 4 * M + 3 * n + 20 := by
    change 1 ≤ _
    omega
  refine ⟨multiDSClampReply (msgCap κ) r, WordInterface.mem_support_lowerWith_query
    (WordInterface.net (multiBCNetPort n)) (.inr (_, bq)) _ _ ?_, ?_⟩ <;>
    rcases r with _ | ⟨_ | m, _, _⟩ | _ <;> dsimp only [multiDSClampReply] <;> try split_ifs with h
  any_goals first | exact hack | simp only [h, ↓reduceIte]
  have hset := length_broadcastPartySetDecoder (∅ : Finset (Fin n))
  change (encSum (multiBCPartyPort n).reply (encSilentOption (encProd (encSilentOption encBits)
    (encProd (encSilentOption (encSilentOption encBits)) (encBroadcastPartySet n))))
      (.inr (some (some m, none, ∅)))).length ≤ _
  enc_len [hset]

/-- For polynomially bounded broadcast payload caps, the composed simulator is steady even though
the signature-layer simulator alone is not: broadcast replies are clamped to `msgCap κ` bits, and
only `stepParty` activations reach the ideal broadcast. -/
theorem steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hpoly : Cslib.PolynomiallyBounded msgCap) :
    SteadyAdversaryAdmissible (multiBCNetPort n) (multiDSSigRoutedNetPort n)
      (multiDSWordSimOfEUFCMA S n t cap msgCap) := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  let port := multiDSSigRoutedNetPort n
  have hq := port.queryDecoder.computableInPolyTime.encoding_comp
  refine .of_support_lowerWith_subset (multiDSWordSimOfEUFCMA_isPPT S n t hcap hmsgCap)
    (b₀ := fun κ => 4 * (c * (κ + 1) ^ d) + 3 * n + 20) (by realize_ppt)
    (fun κ C q s => ReplyStable.map _ (.runFrom (replyStable_multiDSWordSim n t (hcd κ) C) _ _))
    (budget := fun p w => 2 * ((port.query (port.queryDecoder.decode w)).length +
      c * (p.secParam + 1) ^ d + n + 6)) (by realize_ppt) fun p req s =>
    isCostBounded_multiDSWordSimOfEUFCMA_of_step
      (g := fun u => 2 * (((multiDSRoutedNetPort n).query (.inr (.inl u))).length +
        msgCap p.secParam + n + 6))
      (fun u st => isCostBounded_multiDSWordSim n t cap msgCap _ _ (.inr (.inl u)) st)
      (port.queryDecoder.decode req) s fun u hu => by
        have := hcd p.secParam
        rw [hu]
        have hlen : ((multiDSRoutedNetPort n).query (.inr (.inl u))).length =
            (port.query (.inr (.inl u))).length := rfl
        exact Nat.mul_le_mul_left 2 (by omega)

private abbrev ChainsWithin {n : ℕ} (M : ℕ) (chains : Finset (SyncSigChain n (List Bool))) :
    Prop := ∀ ch ∈ chains, ch.msg.length ≤ M ∧ ch.signers.length ≤ n + 1

private abbrev PartyReplyOk {n : ℕ} (mc : ℕ) (r : Option (SyncSigOut n (List Bool))) : Prop :=
  r = none ∨ r = some .ack ∨ ∃ rd chains, r = some (.inbox rd chains) ∧
    ∀ ch ∈ chains, ch.msg.length ≤ mc ∧ ch.signers.length ≤ n

private abbrev sigNetR (n : ℕ) := RoutedNetR (SyncSigOut n (List Bool)) (SyncSigFullNetR n)

private abbrev sigPartyIface (n : ℕ) [NeZero n] := WordInterface.net (multiSyncSigPartyPort n)

private abbrev sigIface (n : ℕ) [NeZero n] :=
  WordInterface.protocol (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)

private abbrev sigCallee (S : WordSignatureScheme) (n rounds : ℕ) (cap msgCap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin n)) :=
  corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap κ C)

private abbrev sigHybrid (n t : ℕ) (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  hybridWrap (NQ := MultiSyncSigRealQ n) (NR := sigNetR n) (multiDSHybrid n t cap msgCap κ C)

private abbrev ChainLenBound (n t M B : ℕ) [NeZero n] : Prop :=
  ∀ r ≤ t + 2, ∀ chains : Finset (SyncSigChain n (List Bool)), ChainsWithin M chains →
    ((multiSyncSigPartyPort n).reply (some (.inbox r chains))).length ≤ B ∧
      ((syncSigInPort n).query (.sendRound r chains)).length ≤ B

private abbrev dsReplyCap (n B : ℕ) [NeZero n] : ℕ :=
  B + ((multiSyncSigPartyPort n).reply none).length +
    ((multiSyncSigPartyPort n).reply (some .ack)).length + 1

private theorem dsReplyCap_bounds (n B : ℕ) [NeZero n] :
    B ≤ dsReplyCap n B ∧ ((multiSyncSigPartyPort n).reply none).length + 1 ≤ dsReplyCap n B ∧
      ((multiSyncSigPartyPort n).reply (some .ack)).length ≤ dsReplyCap n B := by
  dsimp only [dsReplyCap]
  omega

private theorem mem_lowerWith_map {ι α β : Type} {I : ι → Type} {iI : WordInterface I} {b : ℕ}
    {p : ProbOracleComp I α} {a : α} (f : α → β)
    (h : a ∈ OracleComp.support (ProbOracleComp.lowerWith iI b p)) :
    f a ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (f <$> p)) := by
  rw [ProbOracleComp.lowerWith_map]
  exact OracleComp.mem_supportWith_map_iff.mpr ⟨a, h, rfl⟩

private theorem exists_chainsWithin_length_le (M : ℕ) : ∃ B, ChainLenBound n t M B := by
  have hfin : {ch : SyncSigChain n (List Bool) |
      ch.msg.length ≤ M ∧ ch.signers.length ≤ n + 1}.Finite :=
    ((List.finite_length_le Bool M).prod (List.finite_length_le (Fin n) (n + 1))).preimage
      (f := fun ch : SyncSigChain n (List Bool) => (ch.msg, ch.signers))
      fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simpa using h
  let f (x : ℕ × Finset (SyncSigChain n (List Bool))) :=
    ((multiSyncSigPartyPort n).reply (some (.inbox x.1 x.2))).length +
      ((syncSigInPort n).query (.sendRound x.1 x.2)).length
  refine ⟨(Finset.range (t + 3) ×ˢ hfin.toFinset.powerset).sup f, fun r hr chains h => ?_⟩
  have hle := Finset.le_sup (f := f) (b := (r, chains))
    (s := Finset.range (t + 3) ×ˢ hfin.toFinset.powerset) (by
      simpa [Finset.subset_iff, Nat.lt_succ_iff] using ⟨hr, h⟩)
  exact ⟨(Nat.le_add_right _ _).trans hle, (Nat.le_add_left _ _).trans hle⟩

omit [NeZero n] in
private theorem multiSyncSig_party_step {S n} (rounds : ℕ) {κ b : ℕ} {C : Finset (Fin n)}
    {i : Fin n} {k : MultiBCSid n} {x : SyncSigIn n (List Bool)} {s : MultiSyncSigProtoState S n κ}
    {y} (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((sigCallee S n rounds cap msgCap κ C).handle (.inl (i, (k, x)))).run s))) :
    PartyReplyOk (msgCap κ) y.1 ∧
    ∀ r chains, x = .sendRound r chains → (y.1 = none ∨ y.1 = some .ack) ∧
      (syncSigInFits (msgCap κ) x = false → y.2 = s) := by
  have hmap {α β : Type} {f : α → β} {p : ProbComp α} {y} (h : y ∈ (f <$> p).eval.support) :
      ∃ a ∈ p.eval.support, f a = y := by simpa using h
  have hpure {α : Type} {a y : α} (h : y ∈ (pure a : ProbComp α).eval.support) : y = a := by
    simpa using h
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem C _ hi] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨.inl rfl, fun _ _ _ => ⟨.inl rfl, fun _ => rfl⟩⟩
  rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
  replace hy := mem_support_of_lowerWith_sample ((congrArg (fun prog => y ∈ OracleComp.support
    (ProbOracleComp.lowerWith WordInterface.empty b prog))
    (multiSyncSigProtocol_handle_eq S rounds cap msgCap C (.inl (i, (k, x))) s)).mp hy)
  dsimp only [multiSyncSigProtocolStep] at hy
  split_ifs at hy with hg
  · obtain ⟨⟨rep, st'⟩, hrep, rfl⟩ := hmap hy
    dsimp only [syncSigProtocolStep] at hrep
    rw [ite_eq_right hi] at hrep
    cases x with
    | readInbox =>
      obtain ⟨rfl, -⟩ := Prod.mk.inj (hpure hrep)
      refine ⟨.inr (.inr ⟨_, _, rfl, fun ch hch => ?_⟩), nofun⟩
      obtain ⟨hch, hlen⟩ := Finset.mem_filter.mp hch
      obtain ⟨sc, hsc, rfl⟩ := Finset.mem_image.mp hch
      dsimp only [verifiedInbox] at hsc
      split_ifs at hsc
      · exact absurd hsc (Finset.notMem_empty _)
      have hv := (Finset.mem_filter.mp hsc).2
      simp only [SyncSignedChain.verify, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hlen, hv.1.1.2.length_le_card.trans_eq (Fintype.card_fin n)⟩
    | sendRound r chains =>
      obtain rfl : rep = some .ack := by
        dsimp only at hrep
        split_ifs at hrep
        iterate 2
          obtain ⟨_, -, h⟩ := hmap hrep
          exact (Prod.mk.inj h).1.symm
        exact (Prod.mk.inj (hpure hrep)).1
      exact ⟨.inr (.inl rfl), fun _ _ _ => ⟨.inr rfl, fun h => by simp [hg.2.2] at h⟩⟩
  · obtain rfl := hpure hy
    exact ⟨.inl rfl, fun _ _ _ => ⟨.inl rfl, fun _ => rfl⟩⟩

omit [NeZero n] in
private theorem signers_length_dsRoundCompute_le {n t : ℕ} (sender i : Fin n) (r : ℕ)
    {inbox chains : Finset (SyncSigChain n (List Bool))} {st : DSHybridState n (List Bool)}
    (hin : ∀ ch ∈ inbox, ch.signers.length ≤ n)
    (h : (dsRoundCompute sender t i r inbox st).2 = some chains) :
    ∀ ch ∈ chains, ch.signers.length ≤ n + 1 := by
  intro ch hch
  dsimp only [dsRoundCompute] at h
  split_ifs at h
  · split at h <;> cases h
    obtain rfl := Finset.mem_singleton.mp hch
    exact Nat.le_add_left 1 n
  · cases h
    exact absurd hch (Finset.notMem_empty _)
  · cases h
    obtain ⟨ch', hch', rfl⟩ := Finset.mem_image.mp hch
    simpa using hin ch' (Finset.mem_filter.mp hch').1

private theorem stepParty_fitPost {κ b B L G : ℕ} {C : Finset (Fin n)} (hM : msgCap κ ≤ M)
    (hB : ChainLenBound n t M B) (hbL : dsReplyCap n B ≤ L) {k : MultiBCSid n} {i : Fin n}
    {size : MultiSyncSigProtoState S n κ → ℕ} {sD : MultiSyncSigProtoState S n κ}
    (hstep : ∀ x s, ((syncSigInPort n).query x).length ≤ B → size s ≤ size sD + 2 * G →
      ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (((sigCallee S n (t + 1) cap msgCap κ C).handle (.inl (i, (k, x)))).run s)),
      ((multiSyncSigPartyPort n).reply y.1).length ≤ L ∧ size y.2 ≤ size s + G)
    (tbl : (multiDSHybrid n t cap msgCap κ C).State) :
    let prog := ((multiDSHybrid n t cap msgCap κ C).handle (.inr (k, .stepParty i))).run tbl
    RepliesFitPost (sigCallee S n (t + 1) cap msgCap κ C) WordInterface.empty (sigIface n) b L
      (liftParty prog) sD fun y s => y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (sigPartyIface n) (dsReplyCap n B) prog) ∧ size s ≤ size sD + 2 * G := by
  have hq {x r α} {f : _ → ProbOracleComp _ α} {y} (hr : _ ≤ dsReplyCap n B)
      (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (sigPartyIface n) _ (f r))) :=
    WordInterface.mem_lowerWith_bind_iff.mpr ⟨r, WordInterface.mem_support_lowerWith_query
      (sigPartyIface n) (i, x) r (dsReplyCap n B) hr, hy⟩
  obtain ⟨hB0, hnone, hack⟩ := dsReplyCap_bounds n B
  dsimp only [multiDSHybrid, StateT.run]
  split_ifs with hk
  case neg => exact .pure ⟨Set.mem_singleton_self _, Nat.le_add_right _ _⟩
  rw [liftParty_bind, liftParty_query]
  refine (RepliesFitPost.query (post := fun r s => PartyReplyOk (msgCap κ) r ∧ size s ≤ size sD + G)
    fun y hy => let h := hstep _ sD (Nat.zero_le _) (Nat.le_add_right _ _) y hy
      ⟨h.1, (multiSyncSig_party_step (t + 1) hy).1, h.2⟩).bind fun r s ⟨hr, hs⟩ => ?_
  have hs2 : size s ≤ size sD + 2 * G := by omega
  rcases hr with rfl | rfl | ⟨rd, inbox, rfl, hin⟩
  iterate 2 exact .pure ⟨hq (Nat.le_of_succ_le hnone) (Set.mem_singleton_self _), hs2⟩
  dsimp only
  set st := (tbl.lookup k).getD {}
  by_cases hc : st.nextRound i ≠ rd ∨ t + 1 < rd
  · rw [show dsRoundCompute k.sender t i rd inbox st = (st, none) from ite_eq_left hc]
    exact .pure ⟨hq ((hB (t + 2) le_rfl ∅ fun _ h => (Finset.notMem_empty _ h).elim).1.trans hB0)
      (by simp [show dsRoundCompute k.sender t i (t + 2) ∅ st = (st, none) from
        ite_eq_left (.inr (Nat.lt_succ_self _))]), hs2⟩
  have hrep := (hB rd (by omega) inbox fun c h => ⟨(hin c h).1.trans hM, (hin c h).2.step⟩).1
  cases hres : (dsRoundCompute k.sender t i rd inbox st).2 with
  | none => exact .pure ⟨hq (hrep.trans hB0) (by simp [hres]), hs2⟩
  | some chains =>
    dsimp only
    rw [liftParty_bind, liftParty_query]
    refine (RepliesFitPost.query (post := fun _ s' => size s' ≤ size s + G) fun y hy => ?_).bind
      fun _ _ h => .pure ⟨hq (hrep.trans hB0) ?_, by omega⟩
    · have hp := (multiSyncSig_party_step (t + 1) hy).2 rd chains rfl
      cases hfit : syncSigInFits (msgCap κ) (.sendRound rd chains)
      · exact ⟨(by rcases hp.1 with h | h <;> rw [h] <;> omega :
          ((multiSyncSigPartyPort n).reply y.1).length ≤ L), hp.2 hfit ▸ Nat.le_add_right _ _⟩
      · exact hstep _ s (hB rd (by omega) chains fun c h => ⟨(of_decide_eq_true hfit c h).trans hM,
          signers_length_dsRoundCompute_le k.sender i rd (fun c hc => (hin c hc).2) hres c h⟩).2
          hs2 y hy
    · simp only [hres]
      exact hq (Nat.le_of_succ_le hnone) (Set.mem_singleton_self _)

/-- The signature-based broadcast protocol is strict PPT for payload caps bounded by a constant `M`.
Its hybrid layer forwards chain sets whose length no request bounds, so the proof uses that honest
parties only exchange chains of at most `n + 1` signers and `M` payload bits (unlike
`steadyAdversaryAdmissible_multiDSWordSimOfEUFCMA`, which only needs `PolynomiallyBounded msgCap`).
-/
theorem multiDSWordProtocolOfEUFCMA_isPPT (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) (hM : ∀ κ, msgCap κ ≤ M) :
    (multiDSWordProtocolOfEUFCMA S n t cap msgCap).IsPPT
      (multiBCPartyPort n) (multiDSSigFullNetPort n) := by
  obtain ⟨B, hB⟩ := exists_chainsWithin_length_le n t M
  let pP := multiBCPartyPort n
  let nP := multiDSSigFullNetPort n
  let u (w : List Bool) := (pP.query (pP.queryDecoder.decode w)).length +
    (nP.query (nP.queryDecoder.decode w)).length + (2 * n + B + 20)
  obtain ⟨a⟩ := multiDSHybrid_isPPT n t hcap hmsgCap
  obtain ⟨d⟩ := (multiSyncSigProtocol_isPPT S n (t + 1) hcap hmsgCap).corruptRouter
    (WordPort.computable_partyIndex (multiSyncSigInPort n))
  refine a.hybridWrap.isPPT_comp_of_repliesFitPost (A := sigHybrid n t cap msgCap) d
    (dsReplyCap n B) 2 (u := u) (by
      have h1 := pP.queryDecoder.computableInPolyTime.encoding_comp
      have h2 := nP.queryDecoder.computableInPolyTime.encoding_comp
      realize_ppt [u]) fun p req sA sD L G size hbL hstep => ?_
  let iE := WordInterface.protocol pP nP
  have hreq : (iE.request (iE.decodeQuery req.1 req.2)).length + (2 * n + B + 20) ≤ u req.2 :=
    match req with
    | ⟨.inl (), _⟩ => Nat.add_le_add_right (Nat.le_add_right _ _) _
    | ⟨.inr (), _⟩ => Nat.add_le_add_right (Nat.le_add_left _ _) _
  generalize iE.decodeQuery req.1 req.2 = q at hreq ⊢
  generalize hprog : ((sigHybrid n t cap msgCap p.secParam p.corrupted).handle q).run sA = prog
  rcases q with ⟨i, k, x⟩ | ⟨k, ⟨i⟩⟩ | sq
  · obtain ⟨y, rfl⟩ : ∃ y, prog = pure y := hprog ▸ by
      change ∃ y, liftParty (((multiDSHybrid n t cap msgCap _ _).handle _).run sA) = _
      dsimp only [multiDSHybrid, StateT.run]
      split_ifs <;> cases x <;> exact ⟨_, rfl⟩
    exact .pure ⟨⟨y.1, by simp⟩, Nat.le_add_right _ _⟩
  · obtain rfl := hprog.symm.trans (hybridWrap_handle_inr_inl (NQ := MultiSyncSigRealQ n)
      (NR := sigNetR n) _ (k, .stepParty i) sA)
    refine .map ((stepParty_fitPost (S := S) n t (hM p.secParam) hB hbL
      (fun x s hx => hstep (.inl (i, (k, x))) s (le_trans ?_ hreq)) sA).mono fun y _ h =>
        ⟨⟨_, mem_lowerWith_map _
          ((support_lowerWith_liftParty _ (multiSyncSigRealNetPort n) _ _).symm ▸ h.1)⟩, h.2⟩)
    have := i.isLt
    change (encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n) (syncSigInPort n).query)
      (i, (k, x))).length ≤ (encSum (encProd (encMultiBCSid n) (dsNetPort n).query)
        (multiSyncSigRealNetPort n).query (.inl (k, .stepParty i))).length + _
    enc_len [encFinEnum_fin_apply]
  · obtain rfl := hprog.symm.trans (hybridWrap_handle_inr_inr (NR := sigNetR n) _ sq sA)
    refine .map (.query fun y hy => let h := hstep (.inr sq) sD ((Nat.le_succ _).trans
        ((Nat.le_add_right _ _).trans hreq)) (Nat.le_add_right _ _) y hy
      ⟨h.1, ⟨.inr (.inl none), mem_lowerWith_map _ (WordInterface.mem_support_lowerWith_query
        (sigIface n) (.inr sq) (.inl none) _ (dsReplyCap_bounds n B).2.1)⟩, by omega⟩)

end Broadcast

end Cslib.Crypto.Protocols.UC.DolevStrong

end
