/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Functionality
public import CslibFrontier.Crypto.Protocols.UC.PPT.FullCorruption
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Hybrid
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Data.List.Flatten
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Multi-Round Reactive SFE: Per-Round Coin-Sharing Hybrid and Simulators

Original library construction (no cited external theorem; historical background `#1212` and
`#5285`) reducing randomized multi-round reactive SFE (`fReactiveRandSFE`) to deterministic
multi-round reactive SFE (`fReactiveSFE`) via per-round XOR coin sharing.

In every round `r`, each party appends a fresh uniform `wRand κ`-bit share `t` to its `wIn κ`-bit
input (`reactiveRandHybrid`) and invokes the deterministic reactive subroutine on the augmented
parameters `reactiveRandDetCfg cfg wRand` and deterministic transition function
`reactiveRandDetF n cfg wRand F`, which extracts all `n` shares, XORs them via `BitString.listXor`,
and evaluates `F`.

* When some party is honest (`Cset ≠ Finset.univ`), the stateless simulator `reactiveRandHonestSim`
  strips the `wRand κ`-bit share from well-formed corrupted party inputs, forwards polls and
  backdoor queries, and maps inert or wrong-length activations to a side-effect-free status query
  `.inr (.query 0)`.
* When every party is corrupted (`Cset = Finset.univ`), `reactiveRandSim` runs
  `reactiveRandProtocol` locally via `fullCorruptionSim`.

## Model boundary

Fixed constant party count `n` (`[NeZero n]` for word ports and strict-PPT certificates; all
`n : ℕ` for definitions, `reactiveRandDetF_eq_of_length`, `computable_reactiveRandDetF`, and
`isBounded_reactiveRandHybrid`), single session, static corruption, pull-based binary word-port UC
model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed. Exact
simulation, `Profile.execCut` emulation, and bit-OT composition live in `ReactiveSFE.Randomized`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveRandDetCfg`, `Cslib.Crypto.Protocols.UC.reactiveRandDetF`:
  augmented parameters and deterministic XOR-coin-sharing transition function.
* `Cslib.Crypto.Protocols.UC.reactiveRandHybrid`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandRealQ`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandRealR`,
  `Cslib.Crypto.Protocols.UC.reactiveRandRealNetPort`,
  `Cslib.Crypto.Protocols.UC.reactiveRandProtocol`: stateless coin-sharing hybrid, word port, and
  composed protocol over ideal deterministic `fReactiveSFE`.
* `Cslib.Crypto.Protocols.UC.reactiveRandSimQuery`,
  `Cslib.Crypto.Protocols.UC.reactiveRandSimReply`,
  `Cslib.Crypto.Protocols.UC.reactiveRandHonestSim`,
  `Cslib.Crypto.Protocols.UC.reactiveRandSim`: straight-line simulators.

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveRandDetF_eq_of_length`,
  `Cslib.Crypto.Protocols.UC.computable_reactiveRandDetF`: block-extraction identity and uniform
  polynomial-time computability of the deterministic coin-sharing transition.
* `Cslib.Crypto.Protocols.UC.isBounded_reactiveRandHybrid`,
  `Cslib.Crypto.Protocols.UC.reactiveRandHybrid_isPPT`,
  `Cslib.Crypto.Protocols.UC.reactiveRandHybrid_isCostBounded`,
  `Cslib.Crypto.Protocols.UC.reactiveRandHybrid_isPPT_compose`,
  `Cslib.Crypto.Protocols.UC.reactiveRandProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.reactiveRandHonestSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.reactiveRandHonestSim_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.reactiveRandSim_isPPT`: call bound, generic strict-PPT composition,
  reply bound, and simulator strict-PPT certificates.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  sharing from randomized to deterministic functionalities.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### Deterministic XOR-coin-sharing transition, hybrid protocol, and simulators -/

/-- Augmented `ReactiveSFEParams` appending a `wRand κ`-bit random share to each party's input. -/
@[expose] def reactiveRandDetCfg (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ) : ReactiveSFEParams :=
  { cfg with wIn := fun κ => cfg.wIn κ + wRand κ }

/-- Deterministic transition function on `(κ, st ‖ (x₀ ‖ r₀) ‖ ⋯ ‖ (xₙ₋₁ ‖ rₙ₋₁))` that splits
each party's augmented `(wIn κ + wRand κ)`-bit block into input `xⱼ` and tape share `rⱼ`, XORs all
`n` shares into a `wRand κ`-bit tape via `BitString.listXor`, and evaluates `F`. -/
@[expose] def reactiveRandDetF (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) : ℕ × List Bool → List Bool :=
  fun (κ, u) =>
    let wS := cfg.wState κ
    let wI := cfg.wIn κ
    let wR := wRand κ
    let blk := wI + wR
    let rest := u.drop wS
    let xs := (List.ofFn fun j : Fin n => (rest.drop (j.val * blk)).take wI).flatten
    let rs := List.ofFn fun j : Fin n => (rest.drop (j.val * blk + wI)).take wR
    F (κ, u.take wS ++ xs ++ BitString.listXor wR rs)

/-- On well-formed `st ‖ (x₀ ‖ r₀) ‖ ⋯ ‖ (xₙ₋₁ ‖ rₙ₋₁)`, `reactiveRandDetF` evaluates `F` on
`st ‖ x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ (r₀ ⊕ ⋯ ⊕ rₙ₋₁)`. -/
theorem reactiveRandDetF_eq_of_length {n : ℕ} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (κ : ℕ) {st : List Bool} {x r : Fin n → List Bool}
    (hst : st.length = cfg.wState κ) (hx : ∀ j, (x j).length = cfg.wIn κ)
    (hr : ∀ j, (r j).length = wRand κ) :
    reactiveRandDetF n cfg wRand F (κ, st ++ (List.ofFn fun j => x j ++ r j).flatten) =
      F (κ, st ++ (List.ofFn x).flatten ++ BitString.listXor (wRand κ) (List.ofFn r)) := by
  let L := List.ofFn fun k => x k ++ r k
  have hslice (j : Fin n) : (L.flatten.drop (j.val * (cfg.wIn κ + wRand κ))).take
      (cfg.wIn κ + wRand κ) = x j ++ r j := by
    have hpref : (L.take j.val).flatten.length = j.val * (cfg.wIn κ + wRand κ) := by
      have hl : List.length ∘ (fun k => x k ++ r k) = fun _ => cfg.wIn κ + wRand κ :=
        funext fun k => by rw [Function.comp_apply, List.length_append, hx k, hr k]
      simp [L, List.length_flatten, List.map_take, List.map_ofFn, hl, List.ofFn_const]
    have hdrop := List.drop_flatten_take L (show j.val < L.length by simp [L])
    rw [hpref, List.getElem_ofFn] at hdrop
    rw [hdrop, List.take_left' (by rw [List.length_append, hx j, hr j])]
  have hxj (j : Fin n) :
      (L.flatten.drop (j.val * (cfg.wIn κ + wRand κ))).take (cfg.wIn κ) = x j := by
    have h1 := congrArg (List.take (cfg.wIn κ)) (hslice j)
    simpa [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.take_left' (hx j)] using h1
  have hrj (j : Fin n) :
      (L.flatten.drop (j.val * (cfg.wIn κ + wRand κ) + cfg.wIn κ)).take (wRand κ) = r j := by
    have h1 := congrArg (List.drop (cfg.wIn κ)) (hslice j)
    simpa [List.drop_take, List.drop_drop, List.drop_left' (hx j)] using h1
  simp only [reactiveRandDetF, List.take_left' hst, List.drop_left' hst, L, hxj, hrj]

/-- `reactiveRandDetF` is polynomial-time computable whenever `wState`, `wIn`, and `wRand` are
unary-to-unary and `F` is polynomial-time computable (all `n : ℕ`). -/
theorem computable_reactiveRandDetF (n : ℕ) {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool}
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (reactiveRandDetF n cfg wRand F) (encProd encUnary encBits) encBits := by
  open ComputableInPolyTime in
  have hκ := fst encUnary encBits
  have hu := snd encUnary encBits
  have hS := hwS.comp hκ
  have hI := hwI.comp hκ
  have hR := hwR.comp hκ
  have hB := unary_add' hI hR
  have hrest := bitsDropWithInput hu hS
  have hxs := bitsFlatten (ofFn_finFn (finFn fun j : Fin n =>
    bitsTakeWithInput (bitsDropWithInput hrest (unary_mul' (const j.val) hB)) hI))
  have hrs := ofFn_finFn (finFn fun j : Fin n =>
    bitsTakeWithInput (bitsDropWithInput hrest (unary_add' (unary_mul' (const j.val) hB) hI)) hR)
  exact hF.comp (hκ.prod (bitsAppend (bitsAppend (bitsTakeWithInput hu hS) hxs)
    (bitsXorWithInput hR hrs)))

/-- Stateless multi-round coin-sharing hybrid protocol: on `input r x`, draws a uniform
`wRand κ`-bit share `t` and submits `input r (x ++ t)` to the deterministic reactive subroutine;
polls `query r` are forwarded verbatim. -/
@[expose] def reactiveRandHybrid (n : ℕ) (wRand : ℕ → ℕ) :
    HybridProtocol n ReactiveSFEInput (SFEOutput (List Bool)) Unit Unit
      ReactiveSFEInput (SFEOutput (List Bool)) := fun κ _ => {
  State := PUnit
  init := pure PUnit.unit
  handle
    | .inl (i, .input r x) => StateT.lift do
        let t ← ProbOracleComp.sample (BitString.uniformBits (wRand κ))
        ProbOracleComp.query (spec := partySpec n _ _) (i, .input r (x ++ t))
    | .inl (i, .query r) =>
        StateT.lift (ProbOracleComp.query (spec := partySpec n _ _) (i, .query r))
    | .inr () => pure () }

/-- Routed real-world network queries of `reactiveRandProtocol`. -/
abbrev ReactiveRandRealQ (n : ℕ) : Type :=
  RoutedNetQ n ReactiveSFEInput (Unit ⊕ ReactiveSFEIdealQ n)

/-- Routed real-world network replies of `reactiveRandProtocol`. -/
abbrev ReactiveRandRealR (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ ReactiveSFEIdealR n)

/-- Total binary word port of the routed real network of `reactiveRandProtocol` (`n ≥ 1`). -/
abbrev reactiveRandRealNetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveRandRealQ n) (ReactiveRandRealR n) :=
  WordPort.sum (reactiveSFEPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (reactiveSFEIdealNetPort n))

/-- Multi-round coin-sharing protocol over ideal deterministic `fReactiveSFE` evaluating
`reactiveRandDetF n cfg wRand F`. -/
@[expose] def reactiveRandProtocol (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ ReactiveSFEIdealQ n) (Unit ⊕ ReactiveSFEIdealR n) :=
  compose (reactiveRandHybrid n wRand)
    (fReactiveSFE n (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F)).toProtocol

/-- Ideal-network activation simulating a real network query of `reactiveRandProtocol`: strips the
`wRand κ`-bit share from well-formed corrupted party inputs, forwards polls and backdoor queries,
and turns inert or wrong-length activations into a side-effect-free status query `.inr (.query 0)`.
-/
@[expose] def reactiveRandSimQuery {n : ℕ} (a b : ℕ) :
    ReactiveRandRealQ n → ReactiveSFEIdealQ n
  | .inl _ => .inr (.query 0)
  | .inr (.inl ()) => .inr (.query 0)
  | .inr (.inr (.inl (i, .input r y))) =>
      if y.length = a + b then .inl (i, .input r (y.take a)) else .inr (.query 0)
  | .inr (.inr (.inl (i, .query r))) => .inl (i, .query r)
  | .inr (.inr (.inr q)) => .inr q

/-- Real-network reply reconstructed from the simulated ideal-network reply. -/
@[expose] def reactiveRandSimReply {n : ℕ} :
    ReactiveRandRealQ n → ReactiveSFEIdealR n → ReactiveRandRealR n
  | .inl _, _ => .inl none
  | .inr (.inl ()), _ => .inr (.inl ())
  | .inr (.inr (.inl (_, .input _ _))), _ => .inr (.inr (.inl none))
  | .inr (.inr (.inl (_, .query _))), r => .inr (.inr (.inl (r.elim _root_.id fun _ => none)))
  | .inr (.inr (.inr _)), r => .inr (.inr r)

/-- Stateless simulator for `reactiveRandProtocol` whenever some party is honest (`Cset ≠ univ`). -/
@[expose] def reactiveRandHonestSim (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ) :
    Adversary n (ReactiveRandRealQ n) (ReactiveRandRealR n)
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) := fun κ _ => {
  State := PUnit
  init := pure PUnit.unit
  handle := fun q => StateT.lift
    (reactiveRandSimReply q <$> queryNet (reactiveRandSimQuery (cfg.wIn κ) (wRand κ) q)) }

/-- One activation of `reactiveRandHonestSim` makes one ideal query and translates its reply. -/
theorem reactiveRandHonestSim_handle_run (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n)) (q : ReactiveRandRealQ n) (s : PUnit) :
    ((reactiveRandHonestSim n cfg wRand κ Cset).handle q).run s =
      (fun r => (reactiveRandSimReply q r, s)) <$>
        queryNet (reactiveRandSimQuery (cfg.wIn κ) (wRand κ) q) :=
  (StateT.run_lift _ _).trans ((bind_map_left _ _ _).trans (bind_pure_comp _ _))

/-- Straight-line dummy-adversary simulator for `reactiveRandProtocol` across every static
corruption set: `reactiveRandHonestSim` when some party is honest, and `localSim` when
`Cset = Finset.univ`. -/
@[expose] def reactiveRandSim (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) :
    Adversary n (ReactiveRandRealQ n) (ReactiveRandRealR n)
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  fullCorruptionSim (reactiveRandProtocol n cfg wRand F) (reactiveRandHonestSim n cfg wRand)

/-- Every activation of `reactiveRandHybrid` makes at most two calls (coins + one subroutine query).
-/
theorem isBounded_reactiveRandHybrid (n : ℕ) (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveRandHybrid n wRand κ Cset).IsBounded 2 := by
  refine ⟨.pure _ _, fun q (s : PUnit) => ?_⟩
  rcases q with ⟨i, ⟨r, x⟩ | ⟨r⟩⟩ | ⟨⟩
  · have hsub (t : List Bool) : OracleComp.IsQueryBounded (ProbOracleComp.query
        (spec := partySpec n ReactiveSFEInput (SFEOutput (List Bool))) (i, .input r (x ++ t))) 1 :=
      .query _
    dsimp only [reactiveRandHybrid]
    rw [StateT.run_lift]
    exact ((Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded _)).bind
      hsub).bind fun _ => .pure _ 0
  · dsimp only [reactiveRandHybrid]
    rw [StateT.run_lift]
    exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  · exact .pure _ _

/-! ### Uniform strict-PPT certificates for hybrid protocol and simulators -/

section HybridPPT

open ComputableInPolyTime

private theorem isOraclePPTOn_reactiveRandHybrid_handle (n : ℕ) [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite (Unit ⊕ Unit)) encBits)
      (encProd encBits encBits) (fun (p, req, sw) =>
        wordHandle (reactiveRandHybrid n wRand) (WordInterface.net (reactiveSFEPartyPort n))
          (WordInterface.protocol (reactiveSFEPartyPort n)
            (WordPort.ofDecoder Decoder.unit Decoder.unit))
          (fun _ _ => punitWordCodec) p req sw) := by
  let eH := encHandlerCall (encPPTParam n) (encFinite (Unit ⊕ Unit)) encBits
  let port := reactiveSFEPartyPort n
  let q : PPTParam n × ((Unit ⊕ Unit) × List Bool) × List Bool → Fin n × ReactiveSFEInput :=
    fun (_, (_, w), _) => port.queryDecoder.decode w
  have hκ : ComputableInPolyTime (fun x => x.1.secParam) eH encUnary := by realize_ppt [eH]
  have hlim : ComputableInPolyTime (fun x => x.1.replyBound) eH encUnary := by realize_ppt [eH]
  have hq : ComputableInPolyTime q eH port.query := by
    have := port.queryDecoder.computableInPolyTime
    realize_ppt [eH]
  have heq : ComputableInPolyTime (fun x => reactiveSFEInputEquiv (q x).2) eH
      (encProd encNat (encSilentOption encBits)) := hq.snd'.of_enc_eq fun _ => rfl
  have hreq : ComputableInPolyTime (fun p => ((q p.1).1, ReactiveSFEInput.input
      (reactiveSFEInputEquiv (q p.1).2).1 ((reactiveSFEInputEquiv (q p.1).2).2.getD [] ++ p.2)))
      (encProd eH encBits) port.query :=
    (hq.fst'.comp (fst eH encBits)).prod (((heq.fst'.comp (fst eH encBits)).prod
      ((optionSome encBits).comp (((optionGetDWithInput heq.snd' (const [])).comp
        (fst eH encBits)).bitsAppend (snd eH encBits)))).of_enc_eq fun _ => rfl)
  have hparty := ((IsOraclePPTOn.cond heq.snd'.optionIsSome
    (port.lowerWith_sampleBind (lim := fun x => x.1.replyBound)
      (k := fun x t => queryNet ((q x).1, ReactiveSFEInput.input
        (reactiveSFEInputEquiv (q x).2).1 ((reactiveSFEInputEquiv (q x).2).2.getD [] ++ t)))
      (ComputableInPolyTime.uniformBits (hwRand.comp hκ))
      (port.isOraclePPTOn_netCall hreq (hlim.comp (fst eH encBits))))
    (port.isOraclePPTOn_netCall hq hlim)).of_eq (g := fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) a.1.replyBound (match q a with
        | (i, .input r x) => ProbOracleComp.sample (BitString.uniformBits (wRand a.1.secParam))
            >>= fun t => queryNet (i, .input r (x ++ t))
        | (i, .query r) => queryNet (i, .query r))) fun a => by
          rcases q a with ⟨_, ⟨_, _⟩ | ⟨_⟩⟩ <;> rfl).map
    ((of_eq (f := port.reply) (encOut := encBits) fun _ => rfl).prod
      (.const (encOut := encBits) []))
  refine (IsOraclePPTOn.cond (show ComputableInPolyTime
      (fun (_, (tag, _), _) => decide (tag = Sum.inl ())) eH encBool by realize_ppt [eH])
    hparty (show IsOraclePPTOn _ _ (fun _ => pure ([], [])) by realize_ppt [eH])).of_eq ?_
  rintro ⟨p, ⟨⟨⟩ | ⟨⟩, req⟩, sw⟩
  · rw [ite_eq_left (by simp)]
    dsimp only [wordHandle, reactiveRandHybrid, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, q, port]
    rcases (reactiveSFEPartyPort n).queryDecoder.decode req with ⟨_, ⟨_, _⟩ | ⟨_⟩⟩ <;>
      simp only [StateT.run_lift, map_eq_pure_bind, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_pure, bind_assoc, pure_bind, punitWordCodec] <;>
      rfl
  · rw [ite_eq_right (by simp)]
    rfl

private def reactiveRandHybridCert (n : ℕ) [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    PPTCertificate (reactiveRandHybrid n wRand) (WordInterface.net (reactiveSFEPartyPort n))
      (WordInterface.protocol (reactiveSFEPartyPort n)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) where
  codec _ _ := punitWordCodec
  init := (const ([] : List Bool)).isPPTOn
  handle := isOraclePPTOn_reactiveRandHybrid_handle n hwRand
  normalize := const ([] : List Bool)
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve _ _ _ _ h := by
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact le_rfl

/-- `reactiveRandHybrid` is uniform strict PPT for every fixed `n ≥ 1` and unary polynomial-time
share width `wRand`. -/
theorem reactiveRandHybrid_isPPT (n : ℕ) [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    (reactiveRandHybrid n wRand).IsPPT (reactiveSFEPartyPort n)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) (reactiveSFEPartyPort n) :=
  ⟨reactiveRandHybridCert n hwRand⟩

/-- Each activation of `reactiveRandHybrid` sends at most one subroutine query, whose encoded
length plus one is at most the incoming party request length plus `wRand κ + 1` (and `0` on the
`Unit` network port), with private coins uncharged. -/
theorem reactiveRandHybrid_isCostBounded (n : ℕ) [NeZero n] (wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : (Fin n × ReactiveSFEInput) ⊕ Unit) (s : PUnit) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun pq => ((reactiveSFEPartyPort n).query pq).length + 1)
      (((reactiveRandHybrid n wRand κ Cset).handle q).run s)
      (q.elim (fun pq => ((reactiveSFEPartyPort n).query pq).length + wRand κ + 1)
        fun _ => 0) := by
  let pf := reactiveSFEPartyPort n
  rcases q with ⟨i, ⟨r, x⟩ | ⟨r⟩⟩ | ⟨⟩
  · have hlen (t : List Bool) :
        (pf.query (i, .input r (x ++ t))).length =
          (pf.query (i, .input r x)).length + t.length := by
      change (encProd (encFinEnum (Fin n)) (encProd encNat (encSilentOption encBits))
        (i, (r, some (x ++ t)))).length = (encProd (encFinEnum (Fin n))
        (encProd encNat (encSilentOption encBits)) (i, (r, some x))).length + t.length
      enc_len [encSilentOption_some]
    rw [show (((reactiveRandHybrid n wRand κ Cset).handle (.inl (i, .input r x))).run s) = _
      from StateT.run_lift _ _, bind_assoc]
    refine (OracleComp.IsCostBounded.bind_on_support (n := 0)
      (m := (pf.query (i, .input r x)).length + wRand κ + 1)
      (ProbOracleComp.isCostBounded_sample _ _) fun t ht => ?_).mono
      (le_of_eq (Nat.zero_add _))
    refine ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (le_of_eq ?_)
    change (pf.query (i, .input r (x ++ t))).length + 1 + 0 = _
    rw [hlen, (BitString.length_of_mem_support_uniformList (by
      rwa [ProbOracleComp.support_sample, BitString.eval_uniformBits] at ht) : t.length = _)]
  · rw [show (((reactiveRandHybrid n wRand κ Cset).handle (.inl (i, .query r))).run s) = _
      from StateT.run_lift _ _]
    exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono
      ((Nat.add_zero _).trans_le (Nat.add_le_add_right (Nat.le_add_right _ _) 1))
  · exact .pure _ 0

/-- Composing `reactiveRandHybrid n wRand` with **any** uniform strict-PPT protocol `π` over
`reactiveSFEPartyPort n` yields a uniform strict-PPT protocol (fixed `n ≥ 1`). -/
theorem reactiveRandHybrid_isPPT_compose (n : ℕ) [NeZero n] {wRand : ℕ → ℕ}
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    {NQ NR : Type} {π : Protocol n ReactiveSFEInput (SFEOutput (List Bool)) NQ NR}
    {net : WordPort NQ NR} (hπ : π.IsPPT (reactiveSFEPartyPort n) net) :
    (compose (reactiveRandHybrid n wRand) π).IsPPT (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (WordPort.sum (reactiveSFEPartyPort n) net)) := by
  let nq := WordPort.sum (reactiveSFEPartyPort n) net
  let cn := WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) nq
  let pf := reactiveSFEPartyPort n
  refine ((reactiveRandHybridCert n hwRand).hybridWrap (nq := nq)).isPPT_comp_of_steady_cost
    (hπ.corruptRouter (WordPort.computable_partyIndex reactiveSFEInputPort))
    (fun _ _ _ => by simp [PPTCertificate.hybridWrap, PPTCertificate.hybridWrapWith,
      PPTCertificate.hybridWrapWithEquiv, reactiveRandHybridCert])
    (fun p w => (pf.query (pf.queryDecoder.decode w)).length +
      (cn.query (cn.queryDecoder.decode w)).length + wRand p.secParam + 1)
    (by have := cn.queryDecoder.computableInPolyTime.encoding_comp
        have := pf.queryDecoder.computableInPolyTime.encoding_comp
        realize_ppt) fun p req st => ?_
  cases st
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · change OracleComp.IsCostBounded _ (liftParty (((reactiveRandHybrid n wRand p.secParam
      p.corrupted).handle (.inl (pf.queryDecoder.decode w))).run PUnit.unit)) _
    exact (isCostBounded_liftParty nq (reactiveRandHybrid_isCostBounded n wRand p.secParam
      p.corrupted (.inl (pf.queryDecoder.decode w)) PUnit.unit)).mono
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) 1)
  · change OracleComp.IsCostBounded _ (((hybridWrap (reactiveRandHybrid n wRand p.secParam
      p.corrupted)).handle (.inr (cn.queryDecoder.decode w))).run PUnit.unit) _
    rcases cn.queryDecoder.decode w with ⟨⟩ | sq
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inl _ () _)).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _))
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inr _ sq _)).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query _).mono
          (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_left _ _)))))

/-- `reactiveRandProtocol n cfg wRand F` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveRandProtocol_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    (reactiveRandProtocol n cfg wRand F).IsPPT (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (reactiveSFEIdealNetPort n)) :=
  reactiveRandHybrid_isPPT_compose n hwR
    (fReactiveSFE_isPPT n (cfg := reactiveRandDetCfg cfg wRand) hR hwS
      (ComputableInPolyTime.unary_to_binary.comp (hwI.unary_add' hwR)) hwO
      (computable_reactiveRandDetF n hwS hwI hwR hF)).toProtocol

private theorem computable_reactiveRandSimQuery (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    {wRand : ℕ → ℕ} (hwIn : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × ReactiveRandRealQ n => reactiveRandSimQuery (cfg.wIn p.1) (wRand p.1) p.2)
      (encProd encUnary (reactiveRandRealNetPort n).query) (reactiveSFEIdealNetPort n).query := by
  let eP := (reactiveSFEPartyPort n).query
  let eB := (reactiveSFEBackPort n).query
  let q0 : ReactiveSFEIdealQ n := Sum.inr (.query 0)
  refine computable_sumSnd (const q0) (computable_sumSnd (const q0)
    (computable_sumSnd ?_ ((sumInr eP eB).comp (snd encUnary eB))))
  have hκ := fst encUnary eP
  have hq := snd encUnary eP
  have heq : ComputableInPolyTime (fun (_, (_, inp)) => reactiveSFEInputEquiv inp)
      (encProd encUnary eP) (encProd encNat (encSilentOption encBits)) :=
    hq.snd'.of_enc_eq fun _ => rfl
  have hp := fst (encProd encUnary eP) encBits
  have hy := snd (encProd encUnary eP) encBits
  have hlen := (length_bits.comp hy).decide_eq'
    (unary_add' (hwIn.comp (hκ.comp hp)) (hwRand.comp (hκ.comp hp)))
  have hacc : ComputableInPolyTime (fun ((κ, (i, inp)), y) =>
      (Sum.inl (i, .input (reactiveSFEInputEquiv inp).1 (y.take (cfg.wIn κ))) :
        ReactiveSFEIdealQ n)) (encProd (encProd encUnary eP) encBits)
      (reactiveSFEIdealNetPort n).query :=
    (sumInl eP eB).comp ((hq.fst'.comp hp).prod (((heq.fst'.comp hp).prod
      ((optionSome encBits).comp (bitsTakeWithInput hy (hwIn.comp (hκ.comp hp))))).of_enc_eq
      fun _ => rfl))
  have hqry : ComputableInPolyTime (fun (_, (i, inp)) =>
      (Sum.inl (i, .query (reactiveSFEInputEquiv inp).1) : ReactiveSFEIdealQ n))
      (encProd encUnary eP) (reactiveSFEIdealNetPort n).query :=
    (sumInl eP eB).comp (hq.fst'.prod ((heq.fst'.prod
      (const (encOut := encOption encBits) none)).of_enc_eq fun _ => rfl))
  exact (optionElimWithInput (body := fun (κ, (i, inp)) y =>
      if y.length = cfg.wIn κ + wRand κ then
        Sum.inl (i, .input (reactiveSFEInputEquiv inp).1 (y.take (cfg.wIn κ))) else q0)
    heq.snd' hqry (hlen.ite_decide hacc (const q0))).of_enc_eq
    fun ⟨_, _, x⟩ => by cases x <;> rfl

private theorem computable_reactiveRandSimReply (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : ReactiveRandRealQ n × ReactiveSFEIdealR n => reactiveRandSimReply p.1 p.2)
      (encProd (reactiveRandRealNetPort n).query (reactiveSFEIdealNetPort n).reply)
      (reactiveRandRealNetPort n).reply := by
  let eP := (reactiveSFEPartyPort n).reply
  let eU := (WordPort.ofDecoder Decoder.unit Decoder.unit).reply
  let eI := (reactiveSFEIdealNetPort n).reply
  let hwrap := (sumInr eP (encSum eU eI)).comp (sumInr eU eI)
  refine (computable_sumSnd
      (f := fun p : ReactiveSFEIdealR n × ReactiveRandRealQ n => reactiveRandSimReply p.2 p.1)
      (const (Sum.inl none)) (computable_sumSnd (const (Sum.inr (Sum.inl ())))
        (computable_sumSnd ?_ (hwrap.comp (fst eI (reactiveSFEBackPort n).query))))).comp
    ((snd (reactiveRandRealNetPort n).query eI).prod (fst _ _))
  have heq : ComputableInPolyTime (fun (_, (_, inp)) => reactiveSFEInputEquiv inp)
      (encProd eI (reactiveSFEPartyPort n).query) (encProd encNat (encSilentOption encBits)) :=
    (snd _ _).snd'.of_enc_eq fun _ => rfl
  have hout := sumElim (encA := eP) (encB := (reactiveSFEBackPort n).reply) .id' (const none)
  exact (hwrap.comp ((sumInl eP (reactiveSFEBackPort n).reply).comp
    (heq.snd'.optionIsSome.ite' (const none) (hout.comp (fst _ _))))).of_enc_eq
    fun ⟨_, _, x⟩ => by cases x <;> rfl

/-- `reactiveRandHonestSim` is uniform strict PPT for fixed `n ≥ 1` (independent of `F`). -/
theorem reactiveRandHonestSim_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    (hwIn : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary) :
    (reactiveRandHonestSim n cfg wRand).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveRandRealNetPort n) := by
  let real := reactiveRandRealNetPort n
  let ideal := reactiveSFEIdealNetPort n
  let eH := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hq : ComputableInPolyTime (fun (_, (_, req), _) => real.queryDecoder.decode req)
      eH real.query := by
    have := real.queryDecoder.computableInPolyTime
    realize_ppt [eH]
  have hκ : ComputableInPolyTime (fun x => x.1.secParam) eH encUnary := by realize_ppt [eH]
  have hcall := ideal.isOraclePPTOn_netCall ((computable_reactiveRandSimQuery n hwIn hwRand).comp
    (hκ.prod hq)) (limit := fun x => x.1.replyBound) (by realize_ppt [eH])
  have hrep : ComputableInPolyTime (fun ((_, (_, req), _), r) =>
      real.reply (reactiveRandSimReply (real.queryDecoder.decode req) r))
      (encProd eH ideal.reply) encBits :=
    ((computable_reactiveRandSimReply n).comp
      ((hq.comp (fst eH ideal.reply)).prod (snd eH ideal.reply))).of_enc_eq fun _ => rfl
  exact ⟨⟨fun _ _ => punitWordCodec, (const ([] : List Bool)).isPPTOn,
    (hcall.map_with (f := fun (_, (_, req), _) r =>
      (real.reply (reactiveRandSimReply (real.queryDecoder.decode req) r), ([] : List Bool)))
      (hrep.prod (const (encOut := encBits) []))).of_eq fun x => by
        dsimp only [wordHandle]
        rw [reactiveRandHonestSim_handle_run]
        rfl,
    const ([] : List Bool), fun _ _ => 0, PolyBounded.const 0, fun _ _ _ _ h => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      exact Nat.zero_le _⟩⟩

/-- `reactiveRandHonestSim` is globally `Machine.IsReplyBounded` relative to its imported reply
bound (no uniformity hypothesis). -/
theorem reactiveRandHonestSim_isReplyBounded (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) :
    Machine.IsReplyBounded (reactiveRandHonestSim n cfg wRand)
      (WordInterface.net (reactiveSFEIdealNetPort n))
      (WordInterface.net (reactiveRandRealNetPort n)) := by
  obtain ⟨bound, hpoly, hle⟩ :=
    (WordInterface.net (reactiveSFEIdealNetPort n)).exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bound p + 3, by growth_poly,
    fun p q (s : PUnit) (x : ReactiveRandRealR n × PUnit) hx => ?_⟩
  let iI := WordInterface.net (reactiveSFEIdealNetPort n)
  have hx' : x ∈ OracleComp.support (ProbOracleComp.simulate (iI.lowerQuery p.replyBound)
      ((fun r => (reactiveRandSimReply q r, s)) <$>
        queryNet (reactiveRandSimQuery (cfg.wIn p.secParam) (wRand p.secParam) q))) :=
    (congrArg (fun c : ProbOracleComp _ (ReactiveRandRealR n × PUnit) =>
        x ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound c))
      (reactiveRandHonestSim_handle_run n cfg wRand p.secParam p.corrupted q s)).mp hx
  rw [ProbOracleComp.simulate_map] at hx'
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx'
  obtain ⟨u, hu, hdec⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query _ _ _ hr
  have hb := hle p (reactiveRandSimQuery (cfg.wIn p.secParam) (wRand p.secParam) q) u
  rw [List.take_of_length_le hu, hdec] at hb
  refine le_trans ?_ (Nat.add_le_add_right hb 3)
  change ((reactiveRandRealNetPort n).reply (reactiveRandSimReply q r)).length ≤
    ((reactiveSFEIdealNetPort n).reply r).length + 3
  have hinl (o : Option (SFEOutput (List Bool))) :
    ((reactiveSFEIdealNetPort n).reply (.inl o)).length =
    ((reactiveSFEPartyPort n).reply o).length + 1 := rfl
  have h1 (o : Option (SFEOutput (List Bool))) :
    ((reactiveRandRealNetPort n).reply (.inl o)).length =
    ((reactiveSFEPartyPort n).reply o).length + 1 := rfl
  have h2 : ((reactiveRandRealNetPort n).reply (.inr (.inl ()))).length = 2 := rfl
  have h3 (r) : ((reactiveRandRealNetPort n).reply (.inr (.inr r))).length =
    ((reactiveSFEIdealNetPort n).reply r).length + 2 := rfl
  have h0 : ((reactiveSFEPartyPort n).reply none).length = 0 := rfl
  rcases q with _ | (_ | (⟨_, ⟨_, _⟩ | ⟨_⟩⟩ | _)) <;> rcases r with o | b <;>
    simp only [reactiveRandSimReply, Sum.elim_inl, Sum.elim_inr, id_eq, h1, h2, h3, hinl, h0] <;>
    omega

/-- `reactiveRandSim n cfg wRand F` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveRandSim_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    (reactiveRandSim n cfg wRand F).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveRandRealNetPort n) :=
  (reactiveRandHonestSim_isPPT n hwI hwR).fullCorruptionSim
    (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocol_isPPT n hR hwS hwI hwR hwO hF)

end HybridPPT

end Cslib.Crypto.Protocols.UC

end
