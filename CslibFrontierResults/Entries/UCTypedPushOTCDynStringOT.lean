/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.DynStringOT.TypedPush

/-!
# Collected results: embedded `UC.TypedPush` lift of dynamic multi-session string OT
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-typedpush-otc-dyn-string-ot-budgets" where
  title := "Tight call and completion budgets for dynamic multi-session string OT from bit OT in \
    embedded UC.TypedPush (statistical call-bounded model)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isBounded_dynStringOTHybSim,
    isExtQueryBounded_dynStringOTHybSim,
    isExtQueryBounded_compSim_dynStringOTHybSim,
    isQueryBounded_run_dynStringOT_typedPush,
    eval_run_dynStringOT_typedPush_none_eq_zero
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := []; zero hardness \
    assumptions). Companion budget module for uc-typedpush-otc-dyn-string-ot \
    (OTCompleteness/AuthGMWFromHComAnd/DynStringOT/Budgets.lean): 8 total calls and 4 external \
    queries per activation for dynStringOTHybSim SID len (tA * 4 when composed with A), \
    reachable-run sampling budgets for arbitrary fuel, and zero timeout probability at \
    ucPullBridgeFuel bZ tA (real) and ucPullBridgeFuel bZ (tA * 4) (hybrid ideal). Reuses the \
    shared uniform total-call budget 2 for stringOTProtocol len (StringOT/Protocol.lean) and \
    dynStringOTProtocol SID len (DynStringOT.lean), the 4-external-query budget for \
    stringOTSim len (StringOT/Concrete.lean), and the generic 0-init composition and \
    zero-overhead absorption cost bounds for dynMultiSessionHybrid (DynStringOT.lean). Model \
    boundary: statistical call-bounded embedded ucTypedPushSystem only (no WordPort, IsPPT, \
    Computational.Profile.execCut, Computational.EmulatesOn, native PushComponent, or Canetti2020 \
    ITM UC equivalence is claimed)."

register_result "uc-typedpush-otc-dyn-string-ot" where
  title := "Embedded UC.TypedPush pull-bridge lift of dynamic multi-session string OT from bit OT: \
    concrete and asymptotic hybrid-hop and multi-session transfers, honest completeness, and \
    sharp fuel threshold (statistical call-bounded model)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_dynStringOT_hyb_typedPush_of_not_corruptReceiver,
    advantage_dynStringOT_hyb_typedPush_le,
    closeTo_run_dynStringOT_hyb_typedPush_le,
    dynStringOT_hyb_typedPush_indistinguishableWithin,
    dynStringOT_hyb_typedPush_close,
    realizesWithin_dynStringOT_of_fot,
    dynStringOT_typedPush_of_emulatesWithin,
    dynStringOT_typedPush_of_emulates,
    eval_exec_dynStringOTHonestEnv,
    eval_run_dynStringOT_typedPush_honest_complete,
    dynStringOT_typedPush_honest_threshold
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := []; zero hardness \
    assumptions; Canetti2020, CanettiRabin2003, BrassardCrepeauRobert1987, and Crepeau1988 are \
    background context only). Lifts dynStringOTProtocol SID len \
    (OTCompleteness/AuthGMWFromHComAnd/DynStringOT.lean) into the statically typed three-role \
    pull-to-push embedding ucTypedPushSystem (ucProtoComp, ucAdvComp, ucEnvComp), re-exporting \
    budgets from DynStringOT/Budgets.lean (uc-typedpush-otc-dyn-string-ot-budgets). Establishes: \
    (1) concrete and asymptotic hybrid-hop transfers against dynFixedLenOTHybrid SID len with \
    explicit simulator compSim (dynStringOTHybSim SID len): exact PMF (Option Bool) equality for \
    0 ∈ C ∨ 1 ∉ C (covering empty, {0}, and {0, 1}) from external-query bounds on Z and A alone, \
    concrete sampled Game.advantage and pointwise CloseTo (total variation distance on \
    PMF (Option Bool), including none) bounded by (qAbs + 1) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) across all C \
    (including C = {1}) under an external-query bound ProbOracleComp.IsQueryBounded on \
    absorbAdversary C A Z κ z, concrete Game.IndistinguishableWithin on ucTypedPushGame, and \
    unconditional Computational.Close (no IsPPT or hardness premise) at shared fuel >= \
    ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * 4); (2) concrete RealizesWithin for \
    dynStringOTProtocol SID len realizing (fotFixedLen len).multiSession SID for every length \
    schedule len (chaining the 8-bounded dynStringOTHybSim SID len with \
    realizesWithin_dynMultiSession_of_pure, overhead \
    (compSimPoly 1).comp (Polynomial.X + compSimPoly 8), error \
    ((absorbPoly pZ pA).eval κ + 1) • (2 : ℝ≥0)⁻¹ ^ (κ + 1)) and len-unconditional end-to-end \
    ucTypedPushSystem lifts of realizesWithin_dynStringOT_of_fot and realizes_dynStringOT_of_fot \
    via TypedPush.typedPush_of_emulatesWithin and TypedPush.typedPush_of_emulates (existential \
    polynomial-call-bounded simulators because dynMultiSessionSim is private in \
    DynStringOT.lean); and (3) honest-run completeness on dynStringOTHonestEnv \
    (bZ = stringOTCount len κ + 5, via SSP.eval_run_parFinLazy_tagDynSessionProg) with exact \
    threshold 4 * N + 14 < 4 * N + 15 <= ucPullBridgeFuel (N + 5) 1 = 4 * N + 21 (PMF.pure none \
    and advantage 1 for all fuel <= 4 * N + 14, PMF.pure (some true) and advantage 0 for all \
    fuel >= 4 * N + 15 against sufficiently fueled dynFixedLenOTHybrid with \
    dynStringOTHybSim SID len). Model boundary: quantifies strictly over embedded pull-model \
    wrappers in ucTypedPushSystem (not arbitrary native PushComponent or EnvComponent machines, \
    and no equivalence to Canetti2020 ITM UC or Theorem 22 is claimed). DynStringOT.lean is purely \
    statistical and call-bounded (unbounded local computation, noncomputable stringOTSim), so no \
    WordPort, IsPPT, Computational.Profile.execCut, or Computational.EmulatesOn certificate is \
    claimed here (a separate word-state computational dynamic string-OT module lives in \
    CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/DynWordRealize.lean and is not \
    lifted here). Inherits fixed two parties, depth-1 dynamic SIDs, static corruption shared \
    across sessions, and stringOTHybrid's inline authenticated 0 -> 1 ciphertext channel."

end
