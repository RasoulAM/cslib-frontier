/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Fixed-Circuit Strict-PPT Certificates for Passive-OT Two-Party GMW

Intermediate fixed-circuit, semi-honest / passive-OT step toward `#1212` and `#10521` (both issues
remain open, together with growing-circuit-family uniformity `#5285`). All declarations here are
original library results (no cited theorem endpoint is claimed).

Over the total computable binary ports of `GMW2PC.Ports`, this module proves fixed-circuit uniform
strict-PPT certificates and global constant reply-length bounds for `gmwPassiveProtocol C_circ` and
`gmwPassiveSim C_circ`, plus unrestricted `compSim (gmwPassiveSim C_circ) A` closure for every
strict-PPT adversary `A` on an arbitrary control port `ctl : WordPort Q R`. (The ideal SFE
functionality certificates `fsfe_circuitFunctionality_isPPT_of_fixedFinite` and
`fsfe_circuitFunctionality_isReplyBounded` are reused directly from `MaliciousGMW.Certificates` in
`GMW2PC.ExecCut`, not duplicated here.)

* **Shared padded-core-plus-unary-cursor codec:** both `GMWControl.gateDone` and
  `GMWPassiveSimState.gateDone` have type `ℕ`. Splitting each state as `F × ℕ` (finite core `F`
  padded to constant width `2 * Nat.card F + 1`, paired with unary `gateDone`) gives exact encoded
  length `4 * Nat.card F + 3 + gateDone`. Every transition satisfies
  `gateDone' ≤ max C_circ.size gateDone` even on unreachable `gateDone > C_circ.size` states, so
  `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` closes `compSim` with neither
  `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`.
* **Compositional protocol certificate:** `gmwPassiveProtocol_isPPT_of_fixedFinite` certifies
  `gmwHybrid C_circ`, lifts it via `multiHybridWrapCert` (constant per-activation request cost `36`
  via `isCostBounded_multiHybridWrap_handle`), and composes via
  `PPTCertificate.isPPT_comp_of_steady_cost` with `parFinDepCert` over `fotBool_isPPT` routed with
  `Protocol.IsPPT.corruptRouter` and pinned to `∅`.

## Model boundary

* **Semi-honest / passive-OT protocol (not active `fot`):** `gmwPassiveProtocol C_circ` hardcodes
  `sessionRouter ∅` and `(fot Bool).toProtocol κ ∅` rather than `UC.composeMulti`
  (`gmwFotProtocol C_circ`); see `GMW2PC.ActiveSeparation` for the active-OT attack at `C = {0}`.
* **Fixed circuit (`#5285`, `#1212`):** `(n, k, C_circ)` is fixed outside every `.IsPPT` statement,
  and the private state codecs and step certificates use `Decoder.finite` and
  `IsOraclePPTOn.finite_cases` (fixed-instance dispatch). Uniformity is in
  `(κ, replyBound, C, req, state)`, not `poly(n, k, C_circ.size)` across growing circuit families.
* **Pull-based word-port UC (`#10521`, `#1212`):** fixed two-party (`Fin 2`), single-session,
  static-corruption (`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC. No
  equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveSim_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.isPPT_compSim_gmwPassiveSim_of_fixedFinite`: fixed-circuit
  uniform strict-PPT certificates for `gmwPassiveProtocol`, `gmwPassiveSim`, and unrestricted
  `compSim` composition.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveSim_isReplyBounded`: global constant reply-length
  bounds derived from `GMW2PC.Ports`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.4 (pp. 645–649; locator not verified): semi-honest GMW background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Shared padded-core-plus-unary-cursor certificate and dyadic lowering -/

private def encPadded {α : Type} (enc : α ↪ List Bool) (L : ℕ) : α ↪ List Bool where
  toFun x := encProd enc encBits (x, List.replicate (2 * L - 2 * (enc x).length) false)
  inj' _ _ h := (Prod.mk.inj ((encProd enc encBits).injective h)).1

private def decPadded {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) (L : ℕ) :
    Decoder (encPadded enc L) where
  decode w := D.decode (undelimit w)
  decode_enc x := by
    change D.decode (undelimit (encProd enc encBits (x, _))) = x
    rw [undelimit_encProd, D.decode_enc]
  computable := by
    have h : ComputableInPolyTime (fun w => D.decode (undelimit w)) encBits enc :=
      D.computableInPolyTime.comp ComputableInPolyTime.undelimit
    have hpad : ComputableInPolyTime (fun x : α => x) enc (encPadded enc L) := by
      have hw : ComputableInPolyTime
          (fun x : α => encProd encBits encBits
            (enc x, List.replicate (2 * L - 2 * (enc x).length) false)) enc encBits := by
        have _ : ComputableInPolyTime (fun x : α => enc x) enc encBits := .of_eq fun _ => rfl
        realize_ppt
      exact hw.of_enc_eq fun _ => rfl
    exact (hpad.comp h).exists_degree

private noncomputable def encCursorCore (F : Type) [Finite F] : F ↪ List Bool :=
  encPadded (encFinite F) (Nat.card F)

private theorem length_encCursor {S F : Type} [Finite F] (e : S ≃ F × ℕ) (s : S) :
    (encOfEquiv e (encProd (encCursorCore F) encUnary) s).length =
      4 * Nat.card F + 3 + (e s).2 := by
  have hf : (encFinite F (e s).1).length ≤ Nat.card F := (length_encFinite_lt (e s).1).le
  change (encProd (encPadded (encFinite F) (Nat.card F)) encUnary (e s)).length = _
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  change 2 * (encProd (encFinite F) encBits ((e s).1,
    List.replicate (2 * Nat.card F - 2 * (encFinite F (e s).1).length) false)).length + 1 +
    (e s).2 = _
  enc_len [List.length_replicate]

private def clampCursor (gCount d : ℕ) : Fin (gCount + 2) :=
  ⟨min d (gCount + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem computable_clampCursor (gCount : ℕ) :
    ComputableInPolyTime (clampCursor gCount) encUnary (encFinite (Fin (gCount + 2))) := by
  have hmin : ComputableInPolyTime (fun d => min d (gCount + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_min' (by polytime) (by polytime)
  refine ((ComputableInPolyTime.unary_finMod (Nat.succ_pos (gCount + 1))
    (encFinite (Fin (gCount + 2)))).comp hmin).of_enc_eq fun d =>
      congrArg (encFinite (Fin (gCount + 2))) (Fin.ext ?_)
  exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.min_le_right d (gCount + 1)))).symm

private theorem cursorPPTCert_handle {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    [Finite ιE] {S F : Type} [Finite F] [Nonempty F]
    (iI : WordInterface I) (iE : WordInterface E) (e : S ≃ F × ℕ) (gCount : ℕ) (s₀ : S)
    (step : Finset (Fin 2) → (q : ιE) → S → ProbOracleComp I (E q × S))
    (hhigh : ∀ C q f d, gCount < d → step C q (e.symm (f, d)) =
      (fun y => (y.1, e.symm ((e y.2).1, d))) <$> step C q (e.symm (f, gCount + 1)))
    (hlower : ∀ C q s, IsOraclePPTOn (Operation := iI.Channel) encUnary
      (encProd encBits (encProd encBits encUnary))
      (fun limit => (fun y : E q × S => (iE.reply q y.1, encCursorCore F (e y.2).1, (e y.2).2)) <$>
        ProbOracleComp.lowerWith iI limit (step C q s))) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (n := 2)
        (fun _ C => { State := S, init := pure s₀, handle := step C }) iI iE
        (fun _ _ => WordCodec.ofDecoder
          (((decPadded (Decoder.finite F) (Nat.card F)).pair Decoder.unary).mapEquiv e))
        x.1 x.2.1 x.2.2) := by
  let decP := (decPadded (Decoder.finite F) (Nat.card F)).pair Decoder.unary
  let Call := PPTParam 2 × (iE.Channel × List Bool) × List Bool
  let encCall := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let Tag := Finset (Fin 2) × ιE × F × Fin (gCount + 2)
  let tag : Call → Tag := fun x =>
    (x.1.corrupted, iE.decodeQuery x.2.1.1 x.2.1.2,
      (decP.decode x.2.2).1, clampCursor gCount (decP.decode x.2.2).2)
  let branch : Tag → Call → FunctionOracleComp iI.Channel (List Bool × List Bool) :=
    fun ⟨C, q, f, c⟩ x =>
      (fun r : List Bool × List Bool × ℕ =>
        (r.1, encProd encBits encUnary
          (r.2.1, if c.val ≤ gCount then r.2.2 else (decP.decode x.2.2).2))) <$>
        ((fun y : E q × S => (iE.reply q y.1, encCursorCore F (e y.2).1, (e y.2).2)) <$>
          ProbOracleComp.lowerWith iI x.1.replyBound (step C q (e.symm (f, c.val))))
  have _ := iE.computable_fixedDecodeQuery
  have _ := decP.computableInPolyTime
  have _ := computable_clampCursor gCount
  have htag : ComputableInPolyTime tag encCall
      (encProd (encFinite (Finset (Fin 2))) (encProd (encFinite ιE)
        (encProd (encCursorCore F) (encFinite (Fin (gCount + 2)))))) := by
    polytime [encCall, encHandlerCall, tag]
  have hcases : IsOraclePPTOn encCall (encProd encBits encBits) (fun x => branch (tag x) x) :=
    IsOraclePPTOn.finite_cases htag fun ⟨C, q, f, c⟩ => by
      refine ((hlower C q (e.symm (f, c.val))).preprocess
        (input := encCall) (prepare := fun x : Call => x.1.replyBound)
        (by polytime [encCall, encHandlerCall])).map_with ?_
      by_cases hc : c.val ≤ gCount <;> simp only [hc, ↓reduceIte] <;>
        realize_ppt [encCall, encHandlerCall]
  refine hcases.congr fun x σ o t => ?_
  dsimp only [branch, tag, wordHandle, StateT.run, WordCodec.ofDecoder,
    Decoder.mapEquiv, Decoder.map]
  simp only [ProbOracleComp.runWith_map, PMF.map_comp]
  by_cases hd : (decP.decode x.2.2).2 ≤ gCount
  · have hc : (clampCursor gCount (decP.decode x.2.2).2).val = (decP.decode x.2.2).2 :=
      Nat.min_eq_left (Nat.le_succ_of_le hd)
    simp only [hc, hd, ↓reduceIte, Prod.eta]
    rfl
  · have hgt : gCount < (decP.decode x.2.2).2 := Nat.lt_of_not_ge hd
    have hc : (clampCursor gCount (decP.decode x.2.2).2).val = gCount + 1 :=
      Nat.min_eq_right hgt
    have hnc : ¬ gCount + 1 ≤ gCount := Nat.not_succ_le_self gCount
    change _ = PMF.map _ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI x.1.replyBound
      (step x.1.corrupted (iE.decodeQuery x.2.1.1 x.2.1.2)
        (e.symm ((decP.decode x.2.2).1, (decP.decode x.2.2).2)))) t)
    rw [hhigh _ _ _ _ hgt, ProbOracleComp.lowerWith_map, ProbOracleComp.runWith_map, PMF.map_comp]
    simp only [hc, hnc, ↓reduceIte, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    change ((_, _), _) = ((_, encProd (encCursorCore F) encUnary (e (e.symm _))), _)
    rw [e.apply_symm_apply]
    rfl

/-- Shared fixed-instance `PPTCertificate` builder for a `κ`-independent machine whose state splits
as `F × ℕ` (finite core `F` plus an unbounded cursor `d : ℕ` that only affects transitions up to
`gCount` and is preserved unchanged above `gCount`). -/
private noncomputable def cursorPPTCert {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    [Finite ιE] {S F : Type} [Finite F] [Nonempty F]
    (iI : WordInterface I) (iE : WordInterface E) (e : S ≃ F × ℕ) (gCount : ℕ) (s₀ : S)
    (step : Finset (Fin 2) → (q : ιE) → S → ProbOracleComp I (E q × S))
    (hhigh : ∀ C q f d, gCount < d → step C q (e.symm (f, d)) =
      (fun y => (y.1, e.symm ((e y.2).1, d))) <$> step C q (e.symm (f, gCount + 1)))
    (hlower : ∀ C q s, IsOraclePPTOn (Operation := iI.Channel) encUnary
      (encProd encBits (encProd encBits encUnary))
      (fun limit => (fun y : E q × S => (iE.reply q y.1, encCursorCore F (e y.2).1, (e y.2).2)) <$>
        ProbOracleComp.lowerWith iI limit (step C q s)))
    (hgate : ∀ C q s, AllOut (fun y => (e y.2).2 ≤ max gCount (e s).2) (step C q s)) :
    PPTCertificate (n := 2)
      (fun _ C => { State := S, init := pure s₀, handle := step C }) iI iE :=
  let decP := (decPadded (Decoder.finite F) (Nat.card F)).pair Decoder.unary
  let decS := decP.mapEquiv e
  let encS := encOfEquiv e (encProd (encCursorCore F) encUnary)
  { codec := fun _ _ => WordCodec.ofDecoder decS
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encS s₀)).isPPTOn
    normalize := WordCodec.computable_normalize_ofDecoder decS
    handle := cursorPPTCert_handle iI iE e gCount s₀ step hhigh hlower
    growth := fun _ _ => gCount
    growth_poly := PolyBounded.const gCount
    preserve := fun p req s r hr => by
      dsimp only [wordHandle, StateT.run, WordCodec.ofDecoder] at hr
      rw [decS.decode_enc] at hr
      obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      have hg := hgate p.corrupted (iE.decodeQuery req.1 req.2) s v
        (ProbOracleComp.support_lowerWith_subset iI p.replyBound _ hv)
      change (encS v.2).length ≤ (encS s).length + gCount
      rw [length_encCursor, length_encCursor]
      omega }

private theorem isOraclePPTOn_lowerWith_of_dyadic {ι α β : Type} {I : ι → Type}
    [∀ q, Finite (I q)] (iI : WordInterface I) {out : β ↪ List Bool}
    (p : ProbOracleComp I α) (f : α → β) (hp : AreDyadicDraws p) :
    IsOraclePPTOn (Operation := iI.Channel) encUnary out
      (fun limit => f <$> ProbOracleComp.lowerWith iI limit p) := by
  have hmain : ∀ (q : ProbOracleComp I β), AreDyadicDraws q →
      IsOraclePPTOn (Operation := iI.Channel) encUnary out
        (fun limit => ProbOracleComp.lowerWith iI limit q) := by
    intro q hq
    induction q with
    | pure a => exact iI.isOraclePPTOn_lowerWith_pure (lim := id) (by polytime)
    | liftBind cmd cont ih =>
      obtain ⟨hcmd, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      cases cmd with
      | inl m =>
        exact (iI.isOraclePPTOn_lowerWith_sampleBind (lim := id)
          (isPPTOn_fixedDyadicDraw encUnary m hcmd)
          (IsOraclePPTOn.finite_cases (tag := Prod.snd) (by polytime) fun v =>
            (ih v (hcont v)).preprocess (by polytime))).congr fun _ _ _ _ => rfl
      | inr req =>
        have _ := iI.computable_fixedDecodeReply req
        have hdec : ComputableInPolyTime (fun p : ℕ × List Bool => iI.decodeReply req p.2)
            (encProd encUnary encBits) (encFinite (I req)) := by polytime
        refine (iI.isOraclePPTOn_lowerWith_queryBind (lim := id) (q := fun _ => req)
          (k := fun _ w => cont (iI.decodeReply req w)) (by polytime) (by polytime) (by polytime)
          (IsOraclePPTOn.finite_cases hdec fun r =>
            (ih r (hcont r)).preprocess (by polytime))).congr fun _ _ _ _ => ?_
        simp only [iI.decodeReply_reply]
        rfl
  refine (hmain (f <$> p) ?_).congr fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_map]
  rw [map_eq_bind_pure_comp]
  exact hp.bind fun _ => .pure _

private theorem dyadic_sampleUniform {ι α : Type} {E : ι → Type} [Fintype α] [Nonempty α]
    (b : ℕ) (hcard : Fintype.card α = 2 ^ b) :
    AreDyadicDraws (ProbOracleComp.sample (spec := E) ($ᵗ α)) := by
  change AreDyadicDraws (ProbOracleComp.sample (spec := E)
    ((fun i => (Fintype.equivFin α).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)) <$>
      ProbComp.unifFin (Fintype.card α - 1)))
  rw [ProbOracleComp.sample_map, map_eq_bind_pure_comp]
  refine (OracleComp.QueriesSatisfy.query (q := Sum.inl (Fintype.card α - 1)) ?_).bind
    fun _ => .pure _
  rw [Sum.elim_inl, hcard]
  exact isDyadicDraw_two_pow_sub_one b

local macro "gmw_dyadic_step" m:term : tactic => `(tactic|
  repeat first
    | exact OracleComp.QueriesSatisfy.pure _
    | exact dyadic_sampleUniform (α := Bool) 1 (by simp)
    | exact dyadic_sampleUniform (α := BitString $m) $m (by simp [BitString])
    | exact OracleComp.QueriesSatisfy.query (q := Sum.inr _) trivial
    | refine OracleComp.QueriesSatisfy.bind ?_ (fun _ => ?_)
    | split)

/-! ### 2. Fixed-circuit strict-PPT certificate for `gmwPassiveProtocol` -/

private abbrev GMWCore (n gCount : ℕ) : Type :=
  { s : GMWState n gCount // s.ctrl.gateDone = 0 }

private def setGMWGate {n gCount : ℕ} (s : GMWState n gCount) (d : ℕ) : GMWState n gCount :=
  { s with ctrl := { s.ctrl with gateDone := d } }

private def gmwCursorEquiv (n gCount : ℕ) : GMWState n gCount ≃ GMWCore n gCount × ℕ where
  toFun s := (⟨setGMWGate s 0, rfl⟩, s.ctrl.gateDone)
  invFun p := setGMWGate p.1.val p.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨⟨⟨_, _, _, _, _⟩, _, _, _, _, _, _, _⟩, h⟩, _⟩ => by
    dsimp only at h
    subst h
    rfl

private theorem finite_gmwCore (n gCount : ℕ) : Finite (GMWCore n gCount) := by
  let _ := finite_bitPair
  let _ := finite_otPair
  refine Finite.of_injective (fun s : GMWCore n gCount =>
    ((s.val.ctrl.inMask, s.val.ctrl.curPrep, s.val.ctrl.delivered, s.val.ctrl.aborted),
      (s.val.inputs, s.val.gateShare0, s.val.gateShare1, s.val.gateMasks),
      (s.val.gateOTSent, s.val.gateOTChoices, s.val.gateOTOut))) ?_
  rintro ⟨⟨⟨_, _, _, _, _⟩, _, _, _, _, _, _, _⟩, h₁⟩
    ⟨⟨⟨_, _, _, _, _⟩, _, _, _, _, _, _, _⟩, h₂⟩ h
  dsimp only at h₁ h₂
  subst h₁ h₂
  cases h
  rfl

private theorem gmwHybrid_high {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWNetQ) (s : GMWState n C_circ.size)
    {d : ℕ} (hd : C_circ.size < d) :
    ((gmwHybrid C_circ 0 C).handle q).run (setGMWGate s d) =
      (fun y => (y.1, setGMWGate y.2 d)) <$>
        ((gmwHybrid C_circ 0 C).handle q).run (setGMWGate s (C_circ.size + 1)) := by
  have hlt : ¬ d < C_circ.size ∧ ¬ C_circ.size + 1 < C_circ.size := by omega
  have hne : d ≠ C_circ.size ∧ C_circ.size + 1 ≠ C_circ.size := by omega
  rcases q with ⟨_, _ | _⟩ | gq
  · dsimp only [gmwHybrid, StateT.run, setGMWGate]
    split_ifs <;> rfl
  · rfl
  · cases gq <;>
      dsimp only [gmwHybrid, StateT.run, handlePrepMulGate, handleFinishMulGate, setGMWGate,
        GMWControl.canStepGate, GMWControl.canFinishMul, GMWControl.canDeliver,
        GMWControl.inputsShared] <;>
      (try simp only [hlt.1, hlt.2, hne.1, hne.2, ↓reduceDIte, decide_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]) <;>
      (try split_ifs) <;>
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl

private theorem gmwHybrid_gateDone_le {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWNetQ) (s : GMWState n C_circ.size) :
    AllOut (fun y => y.2.ctrl.gateDone ≤ max C_circ.size s.ctrl.gateDone)
      (((gmwHybrid C_circ 0 C).handle q).run s) := by
  rcases q with ⟨_, _ | _⟩ | gq
  · dsimp only [gmwHybrid, StateT.run]
    split_ifs <;> exact allOut_pure (le_max_right _ _)
  · exact allOut_pure (le_max_right _ _)
  · cases gq <;>
      dsimp only [gmwHybrid, StateT.run, handlePrepMulGate, handleFinishMulGate,
        stepLocalGate, stepFinishMulGate, stepPrepMulGate] <;>
      repeat first
        | exact allOut_pure (by
            (try dsimp only)
            omega)
        | refine allOut_bind fun _ => ?_
        | split

private theorem gmwHybrid_cost {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SFEInput (BitString n)) ⊕ GMWNetQ) (s : GMWState n C_circ.size) :
    OracleComp.IsCostBounded
      (hetMultiPartyInterface fun _ : Fin (2 * C_circ.size) => fotBoolPartyPort).requestCost
      (((gmwHybrid C_circ κ C).handle q).run s) 36 := by
  let cost := (hetMultiPartyInterface fun _ : Fin (2 * C_circ.size) => fotBoolPartyPort).requestCost
  have hq (j : Fin (2 * C_circ.size)) (i : Fin 2) (x : OTInput Bool) {α : Type} {m : ℕ}
      (cont : Option (OTOutput Bool) → ProbOracleComp _ α)
      (hc : ∀ r, OracleComp.IsCostBounded cost (cont r) m) :
      OracleComp.IsCostBounded cost (queryOT j i x >>= cont) (m + 9) := by
    have hlen : (fotBoolPartyPort.query (i, x)).length ≤ 8 := by
      fin_cases i <;> rcases x with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;> decide
    exact (OracleComp.IsCostBounded.liftBind _ _ _ hc).mono
      (Nat.add_le_add_left (Nat.succ_le_succ hlen) m)
  rcases q with ⟨_, _ | _⟩ | gq
  · dsimp only [gmwHybrid, StateT.run]
    split_ifs <;> exact .pure _ 36
  · exact .pure _ 36
  · cases gq <;> dsimp only [gmwHybrid, StateT.run, handlePrepMulGate, handleFinishMulGate] <;>
      repeat first
        | exact .pure _ _
        | refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        | refine hq _ _ _ _ fun _ => ?_
        | split

private noncomputable def pinEmptyCert {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin 2) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (c : PPTCertificate M iI iE) : PPTCertificate (n := 2) (fun κ _ => M κ ∅) iI iE :=
  let pin (p : PPTParam 2) : PPTParam 2 := ⟨p.secParam, p.replyBound, ∅⟩
  have hpin : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => (pin x.1, x.2))
      (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits) := by
    realize_ppt [pin]
  { codec := fun κ _ => c.codec κ ∅
    init := c.init.preprocess (prepare := pin) (by realize_ppt [pin])
    handle := c.handle.preprocess
      (prepare := fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool => (pin x.1, x.2))
      (by realize_ppt [pin, encHandlerCall])
    normalize := c.normalize.comp hpin
    growth := fun p w => c.growth (pin p) w
    growth_poly := c.growth_poly.comp hpin.polyBounded_length
    preserve := fun p req s r hr => c.preserve (pin p) req s r hr }

/-- Intermediate fixed-circuit step of `#1212` / `#10521` / `#5285` (falls short of uniform
`poly(n, k, C_circ.size)` strict PPT across growing circuit families because `(n, k, C_circ)` is
fixed outside `Protocol.IsPPT`, and uses a fixed-instance finite-dispatch certificate):
`gmwPassiveProtocol C_circ` is uniform strict PPT over `sfePartyPort 2 n k` and
`gmwPassiveCompNetPort n k C_circ.size` (semi-honest / passive-OT `sessionRouter ∅`; not ITM UC
[Canetti2020]). -/
theorem gmwPassiveProtocol_isPPT_of_fixedFinite {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    (gmwPassiveProtocol C_circ).IsPPT (sfePartyPort 2 n k)
      (gmwPassiveCompNetPort n k C_circ.size) := by
  let _ := finite_sfeInput n
  let _ := finite_gmwNetQ
  let _ := finite_otOutputBool
  let _ : ∀ q, Finite (hetMultiPartySpec (2 * C_circ.size) 2
      (fun _ => OTInput Bool) (fun _ => OTOutput Bool) q) :=
    fun _ => inferInstanceAs (Finite (Option (OTOutput Bool)))
  let _ := finite_gmwCore n C_circ.size
  let _ : Nonempty (GMWCore n C_circ.size) := ⟨⟨{}, rfl⟩⟩
  let hCert : PPTCertificate (gmwHybrid C_circ)
      (hetMultiPartyInterface fun _ : Fin (2 * C_circ.size) => fotBoolPartyPort)
      (WordInterface.protocol (sfePartyPort 2 n k) (gmwOuterNetPort n k C_circ.size)) :=
    cursorPPTCert _ _ (gmwCursorEquiv n C_circ.size) C_circ.size {}
      (fun C q s => ((gmwHybrid C_circ 0 C).handle q).run s)
      (fun C q f _ hd => gmwHybrid_high C_circ C q f.val hd)
      (fun C q s => isOraclePPTOn_lowerWith_of_dyadic _ _ _ (by
        rcases q with ⟨_, _ | _⟩ | gq
        · dsimp only [gmwHybrid, StateT.run]
          gmw_dyadic_step n
        · exact .pure _
        · cases gq <;>
            dsimp only [gmwHybrid, StateT.run, handlePrepMulGate, handleFinishMulGate, queryOT] <;>
            gmw_dyadic_step n))
      (gmwHybrid_gateDone_le C_circ)
  let wCert := multiHybridWrapCert fotBoolIdealNetPort (gmwPassiveCompNetPort n k C_circ.size)
    hCert (fun _ => rfl) (fun _ => rfl) (WordPort.multiNet_decode _ _ _)
  obtain ⟨otCert⟩ := fotBool_isPPT.toProtocol.corruptRouter (WordPort.computable_partyIndex _)
  refine wCert.isPPT_comp_of_steady_cost ⟨parFinDepCert fun _ => pinEmptyCert otCert⟩
    (fun p b w => ((multiHybridWrapCert_growth _ _ hCert _ _ _ ⟨p.secParam, b, p.corrupted⟩ w).trans
      (multiHybridWrapCert_growth _ _ hCert _ _ _ p w).symm).le)
    (fun _ _ => 36) (.const 36) fun p req s =>
      isCostBounded_multiHybridWrap_handle _ _ _ _ _ 36 req s
        (fun _ => gmwHybrid_cost C_circ p.secParam p.corrupted (.inl _) s)
        (fun nq _ _ => gmwHybrid_cost C_circ p.secParam p.corrupted (.inr nq) s)
        (fun _ sq _ _ => by
          rcases sq with ⟨i, ⟨_ | _, _ | _⟩ | (_ | _) | _⟩ | (_ | _ | _) <;>
            (try fin_cases i) <;> decide)

/-! ### 3. Fixed-circuit strict-PPT certificate for `gmwPassiveSim`, reply bounds, and `compSim` -/

private abbrev SimCore (n k gCount : ℕ) : Type :=
  { s : GMWPassiveSimState n k gCount // s.gateDone = 0 }

private def setSimGate {n k gCount : ℕ} (s : GMWPassiveSimState n k gCount) (d : ℕ) :
    GMWPassiveSimState n k gCount :=
  { s with gateDone := d }

private def simCursorEquiv (n k gCount : ℕ) :
    GMWPassiveSimState n k gCount ≃ SimCore n k gCount × ℕ where
  toFun s := (⟨setSimGate s 0, rfl⟩, s.gateDone)
  invFun p := setSimGate p.1.val p.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨s, h⟩, _⟩ => by
    cases s
    dsimp only at h
    subst h
    rfl

private theorem finite_simCore (n k gCount : ℕ) : Finite (SimCore n k gCount) := by
  let _ := finite_bitPair
  let _ := finite_otPair
  let _ := finite_otStatus
  refine Finite.of_injective (fun s : SimCore n k gCount =>
    ((s.val.hasMask, s.val.curPrep, s.val.delivered, s.val.aborted, s.val.in0, s.val.in1),
      (s.val.masks, s.val.gateMasks, s.val.gateShare0, s.val.gateShare1, s.val.gateOTSent),
      (s.val.gateOTChoices, s.val.gateOTPending, s.val.gateOTOut, s.val.peerOut0, s.val.peerOut1,
        s.val.ot))) ?_
  rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ h
  cases s₁
  cases s₂
  dsimp only at h₁ h₂
  subst h₁ h₂
  cases h
  rfl

private theorem gmwPassiveSim_high {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (q : GMWPassiveNetQ n C_circ.size) (s : GMWPassiveSimState n k C_circ.size)
    {d : ℕ} (hd : C_circ.size < d) :
    ((gmwPassiveSim C_circ 0 C).handle q).run (setSimGate s d) =
      (fun y => (y.1, setSimGate y.2 d)) <$>
        ((gmwPassiveSim C_circ 0 C).handle q).run (setSimGate s (C_circ.size + 1)) := by
  have hlt : ¬ d < C_circ.size ∧ ¬ C_circ.size + 1 < C_circ.size := by omega
  have hne : d ≠ C_circ.size ∧ C_circ.size + 1 ≠ C_circ.size := by omega
  rcases q with ⟨_, inp⟩ | (gq | ⟨_, _ | _⟩)
  · dsimp only [gmwPassiveSim, StateT.run, setSimGate]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
    refine bind_congr fun r => ?_
    cases inp <;> cases r <;> split_ifs <;> rfl
  · cases gq with
    | shareInput _ =>
      dsimp only [gmwPassiveSim, StateT.run, simHandleOuter, setSimGate]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
      refine bind_congr fun r => ?_
      rcases r with _ | (_ | _) <;> dsimp only <;> (try split_ifs) <;>
        simp only [bind_assoc, pure_bind]
    | abort =>
      dsimp only [gmwPassiveSim, StateT.run, simHandleOuter, setSimGate]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    | evalLocalGate | prepMulGate | finishMulGate | deliverOutput _ | readView _ =>
      dsimp only [gmwPassiveSim, StateT.run, simHandleOuter, simStepEvalLocalGate,
        simStepPrepMulGate, simStepFinishMulGate, simStepDeliverOutput, setSimGate,
        GMWPassiveSimState.canDeliver, GMWPassiveSimState.canStepGate,
        GMWPassiveSimState.canFinishMul, GMWPassiveSimState.inputsShared]
      (try simp only [hlt.1, hlt.2, hne.1, hne.2, ↓reduceDIte, decide_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte])
      (try split_ifs) <;> rfl
  · rfl
  · rfl

private theorem gmwPassiveSim_gateDone_le {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (q : GMWPassiveNetQ n C_circ.size) (s : GMWPassiveSimState n k C_circ.size) :
    AllOut (fun y => y.2.gateDone ≤ max C_circ.size s.gateDone)
      (((gmwPassiveSim C_circ 0 C).handle q).run s) := by
  rcases q with ⟨_, inp⟩ | (gq | ⟨_, _ | _⟩)
  · dsimp only [gmwPassiveSim, StateT.run]
    refine allOut_bind fun r => ?_
    cases r <;> refine allOut_pure ?_ <;> cases inp <;> dsimp only <;>
      split_ifs <;> exact le_max_right _ _
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    refine (show AllOut (fun w => w.2.gateDone ≤ max C_circ.size s.gateDone)
      (simHandleOuter C_circ C gq s) from ?_) z hz
    cases gq <;>
      dsimp only [simHandleOuter, simStepEvalLocalGate, simStepPrepMulGate,
        simStepFinishMulGate, simStepDeliverOutput] <;>
      repeat first
        | exact allOut_pure (by
            (try dsimp only)
            omega)
        | refine allOut_bind fun _ => ?_
        | split
  · exact allOut_pure (le_max_right _ _)
  · exact allOut_pure (le_max_right _ _)

private noncomputable def gmwPassiveSimCert {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    PPTCertificate (gmwPassiveSim C_circ)
      (WordInterface.net (WordPort.sum (sfePartyPort 2 n k) (sfeBackPort 2)))
      (WordInterface.net (gmwPassiveRealNetPort n k C_circ.size)) :=
  letI := finite_sfeInput n
  letI := finite_gmwPassiveCompNetQ C_circ.size
  letI := finite_gmwAuthIdealR 2 k
  letI := finite_simCore n k C_circ.size
  letI : Nonempty (SimCore n k C_circ.size) := ⟨⟨{}, rfl⟩⟩
  cursorPPTCert
    (WordInterface.net (WordPort.sum (sfePartyPort 2 n k) (sfeBackPort 2)))
    (WordInterface.net (gmwPassiveRealNetPort n k C_circ.size))
    (simCursorEquiv n k C_circ.size) C_circ.size {}
    (fun C q s => ((gmwPassiveSim C_circ 0 C).handle q).run s)
    (fun C q f _ hd => gmwPassiveSim_high C_circ C q f.val hd)
    (fun C q s => isOraclePPTOn_lowerWith_of_dyadic _ _ _ (by
      rcases q with ⟨_, _⟩ | (gq | ⟨_, _ | _⟩)
      · dsimp only [gmwPassiveSim, StateT.run]
        gmw_dyadic_step n
      · dsimp only [gmwPassiveSim, StateT.run]
        rw [map_eq_bind_pure_comp]
        refine OracleComp.QueriesSatisfy.bind ?_ fun _ => .pure _
        cases gq <;>
          dsimp only [simHandleOuter, simStepPrepMulGate, simStepFinishMulGate,
            simStepDeliverOutput] <;>
          gmw_dyadic_step n
      · exact .pure _
      · exact .pure _))
    (gmwPassiveSim_gateDone_le C_circ)

/-- Intermediate fixed-circuit step of `#1212` / `#10521` / `#5285` (falls short of uniform
`poly(n, k, C_circ.size)` strict PPT across growing circuit families because `(n, k, C_circ)` is
fixed outside `Adversary.IsPPT`, and uses a fixed-instance finite-dispatch certificate):
`gmwPassiveSim C_circ` is uniform strict PPT from `gmwPassiveRealNetPort n k C_circ.size` to
`WordPort.sum (sfePartyPort 2 n k) (sfeBackPort 2)` (not ITM UC [Canetti2020]). -/
theorem gmwPassiveSim_isPPT_of_fixedFinite {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    (gmwPassiveSim C_circ).IsPPT (WordPort.sum (sfePartyPort 2 n k) (sfeBackPort 2))
      (gmwPassiveRealNetPort n k C_circ.size) :=
  ⟨gmwPassiveSimCert C_circ⟩

/-- Every activation of `gmwPassiveProtocol C_circ` emits a reply word of bounded constant length
(`6 * n + k + 90 * C_circ.size + 17` bits) on both `sfePartyPort 2 n k` and
`gmwPassiveCompNetPort n k C_circ.size`. -/
theorem gmwPassiveProtocol_isReplyBounded {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Machine.IsReplyBounded (gmwPassiveProtocol C_circ) WordInterface.empty
      (WordInterface.protocol (sfePartyPort 2 n k) (gmwPassiveCompNetPort n k C_circ.size)) :=
  ⟨fun _ => 6 * n + k + 90 * C_circ.size + 17, PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => (length_sfePartyPort_reply_le 2 n k y.1).trans (by
        dsimp only
        omega)
    | .inr _ => length_gmwPassiveCompNetPort_reply_le n k C_circ.size y.1⟩

/-- Every activation of `gmwPassiveSim C_circ` emits a reply word of bounded constant length
(`6 * n + k + 90 * C_circ.size + 18` bits) on `gmwPassiveRealNetPort n k C_circ.size`. -/
theorem gmwPassiveSim_isReplyBounded {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Machine.IsReplyBounded (gmwPassiveSim C_circ)
      (WordInterface.net (WordPort.sum (sfePartyPort 2 n k) (sfeBackPort 2)))
      (WordInterface.net (gmwPassiveRealNetPort n k C_circ.size)) :=
  ⟨fun _ => 6 * n + k + 90 * C_circ.size + 18, PolyBounded.const _, fun _ _ _ y _ =>
    length_gmwPassiveRealNetPort_reply_le n k C_circ.size y.1⟩

/-- Intermediate fixed-circuit step of `#1212` / `#10521` / `#5285`: composing any uniform
strict-PPT adversary `A` (with no `SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded`
hypothesis) with `gmwPassiveSim C_circ` yields a uniform strict-PPT ideal adversary over any
control port `ctl : WordPort Q R`. -/
theorem isPPT_compSim_gmwPassiveSim_of_fixedFinite {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : A.IsPPT (gmwPassiveRealNetPort n k C_circ.size) ctl) :
    (compSim (gmwPassiveSim C_circ) A).IsPPT
      (WordPort.sum (sfePartyPort 2 n k) (sfeBackPort 2)) ctl := by
  let _ := finite_simCore n k C_circ.size
  obtain ⟨certA⟩ := hA
  let B := 4 * Nat.card (SimCore n k C_circ.size) + 3 + C_circ.size
  refine certA.isPPT_comp_of_replyBounded_boundedState (gmwPassiveSimCert C_circ)
    (gmwPassiveSim_isReplyBounded C_circ) (fun _ => B) (PolyBounded.const B) fun p q s y hy => ?_
  let s' : GMWPassiveSimState n k C_circ.size := s
  let y' : GMWPassiveSimState n k C_circ.size := y.2
  have hg : y'.gateDone ≤ max C_circ.size s'.gateDone :=
    gmwPassiveSim_gateDone_le C_circ p.corrupted q s' y
      (ProbOracleComp.support_lowerWith_subset _ p.replyBound _ hy)
  change (encOfEquiv (simCursorEquiv n k C_circ.size)
      (encProd (encCursorCore (SimCore n k C_circ.size)) encUnary) y').length ≤
    max B (encOfEquiv (simCursorEquiv n k C_circ.size)
      (encProd (encCursorCore (SimCore n k C_circ.size)) encUnary) s').length
  rw [length_encCursor, length_encCursor]
  change 4 * Nat.card (SimCore n k C_circ.size) + 3 + y'.gateDone ≤
    max (4 * Nat.card (SimCore n k C_circ.size) + 3 + C_circ.size)
      (4 * Nat.card (SimCore n k C_circ.size) + 3 + s'.gateDone)
  omega

end Cslib.Crypto.Protocols.UC.GMW2PC

end
