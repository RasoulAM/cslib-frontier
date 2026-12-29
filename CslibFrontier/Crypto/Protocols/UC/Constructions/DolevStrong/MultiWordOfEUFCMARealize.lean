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
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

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

Both theorems live in this library's fixed-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (no equivalence with interactive Turing machine UC [Canetti2020] is claimed;
protocol adapted from [DolevStrong1983], §4, Theorem 3, pp. 662–663). `n ≥ 1` and `t : ℕ` are fixed
constants; the implicit padding factor is exponential in `n * (t + 1)` on top of
`dsGrowthConst n t`. No `S.EUFCMA` and no `PolynomiallyBounded` on `cap` or `msgCap` is assumed;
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

end Cslib.Crypto.Protocols.UC.DolevStrong

end
