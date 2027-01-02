/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledgeWitness.WordPort
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledge
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Game.WitnessSearch
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SplitSessionPPT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational impossibility of plain-model UC zero knowledge

This file carries the extraction argument `zkSplitAcceptProb_le_extract_add_advantage` to strict-PPT
parties. Both distinguishers and the extractor are strict PPT when the
protocol, the simulators and the schedule are. Hence, if finding witnesses is hard, a protocol that
UC-emulates `fzk R` is accepted only with negligible probability when prover and verifier run in
independent sessions.

The extractor runs an ideal execution to its end and reads the witness from the state of `fzk R`.
The reply caps (`Computational.ExecCap`) along this ideal execution are derived automatically from
strict PPT of the simulators and the polynomial request cost of the environment: while `fzk R` has
not recorded a statement every reply has length at most one (bounding the simulator's queries and
state at `replyBound = 1`), and once a statement is recorded it is immutable and all replies remain
short.

## Model boundary

Corruption is static, adversaries and auxiliary inputs are uniform, and closeness is
`Computational.Close`. The source profile must admit the dummy adversary and all strict-PPT
environments with a polynomial-time computable request cost; no reply-cap restriction is needed on
the target profile. `WitnessHard` is a hypothesis about `R` and `Gen`. The library does not prove it
for any relation.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ZKSchedule.IsEfficient`: efficient message schedules.
* `Cslib.Crypto.Protocols.UC.WitnessHard`: hardness of finding witnesses.
* `Cslib.Crypto.Protocols.UC.pairVerifierEnv`, `Cslib.Crypto.Protocols.UC.statementProverEnv`: the
  two distinguishers as functions of an auxiliary word.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_corruptVerifierEnv`,
  `Cslib.Crypto.Protocols.UC.isPPT_corruptProverEnv`,
  `Cslib.Crypto.Protocols.UC.isPPT_extractWitness`: efficiency.
* `Cslib.Crypto.Protocols.UC.negligible_zkSplitGame_of_close`: the asymptotic bound for two fixed
  simulators.
* `Cslib.Crypto.Protocols.UC.negligible_zkSplitGame_of_emulatesOn`: the asymptotic bound for
  protocols that UC-emulate `fzk R`.

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

variable {W X NQ NR : Type} {encX : X ↪ List Bool} {encW : W ↪ List Bool}

/-! ### Efficient schedules -/

/-- Word interface of a session of a two-party zero-knowledge protocol facing the dummy
adversary. -/
abbrev zkSessionInterface (decX : Decoder encX) (decW : Decoder encW) (net : WordPort NQ NR) :
    WordInterface (zkSessionSpec X W NQ NR) :=
  WordInterface.exec (zkPartyPort decX decW) (WordPort.sum (zkPartyPort decX decW) net)

/-- A schedule is efficient when it is strict PPT given the encoded statement and its requests have
a polynomial-time computable total length. -/
structure ZKSchedule.IsEfficient (decX : Decoder encX) (decW : Decoder encW) (net : WordPort NQ NR)
    (sched : ZKSchedule X W NQ NR) : Prop where
  /-- Strict PPT in the security parameter, the reply bound and the encoded statement. -/
  ppt : IsOraclePPTOn encEnvParam (encFinite PUnit) fun e : EnvParam =>
    ProbOracleComp.lowerWith
      ((zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)) e.replyBound
      (sched e.secParam (decX.decode e.aux))
  /-- Polynomial-time computable bound on the total request length. -/
  cost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
    ∀ κ z, OracleComp.IsCostBounded
      ((zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)).requestCost
      (sched κ (decX.decode z)) (B (κ, z))

section Programs

variable [DecidableEq X] {decX : Decoder encX} {decW : Decoder encW} {net : WordPort NQ NR}
  {sched : ZKSchedule X W NQ NR} (hsched : sched.IsEfficient decX decW net)
  {pair : List Bool → X × W} (hpair : ComputableInPolyTime pair encBits (encProd encX encW))

include hpair in
omit [DecidableEq X] in
private theorem computable_proveQuery {α : Type} {input : α ↪ List Bool} {aux : α → List Bool}
    (haux : ComputableInPolyTime aux input encBits) :
    ComputableInPolyTime
      (fun a => ((0, .prove (pair (aux a)).1 (pair (aux a)).2) : Fin 2 × ZKInput X W)) input
      (zkPartyPort decX decW).query := by
  have h : ComputableInPolyTime (fun a => ((0 : Fin 2), some (pair (aux a)))) input
      (encProd (encFinEnum (Fin 2)) (encSilentOption (encProd encX encW))) := by
    realize_ppt
  exact h.of_enc_eq fun _ => rfl

include hsched hpair

private theorem isOraclePPTOn_zkSplitTail :
    IsOraclePPTOn encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith
        ((zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)) e.replyBound
        (zkSplitTail sched e.secParam (pair e.aux).1) := by
  let I := (zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)
  let party := zkPartyPort decX decW
  have hs := (hsched.ppt.preprocess
    (prepare := fun e : EnvParam => (⟨e.secParam, e.replyBound, encX (pair e.aux).1⟩ : EnvParam))
    (by realize_ppt))
  have hreply : ComputableInPolyTime
      (fun e : EnvParam => party.reply (some (.verified (pair e.aux).1))) encEnvParam encBits := by
    have h : ComputableInPolyTime (fun e : EnvParam => some (pair e.aux).1) encEnvParam
        (encSilentOption encX) := by realize_ppt
    exact h.encoding_comp.of_enc_eq fun _ => rfl
  refine I.isOraclePPTOn_lowerWith_bind (hs.congr fun e _ _ _ => by rw [decX.decode_enc]) ?_
  refine (I.isOraclePPTOn_lowerWith_queryBind
    (lim := fun a : EnvParam × PUnit => a.1.replyBound)
    (q := fun _ : EnvParam × PUnit => .inr (.inl (1, .query)))
    (k := fun a w => pure (decide (w = party.reply (some (.verified (pair a.1.aux).1)))))
    (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) (by realize_ppt)
    (I.isOraclePPTOn_lowerWith_pure (by realize_ppt))).of_eq fun a => ?_
  refine congrArg _ (bind_congr fun out => congrArg pure (decide_eq_decide.mpr ?_))
  exact party.reply.injective.eq_iff

/-- The split experiment with an efficient schedule is strict PPT in the encoded pair. -/
private theorem isOraclePPTOn_zkSplitProgram :
    IsOraclePPTOn encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith
        ((zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)) e.replyBound
        (zkSplitProgram sched e.secParam (pair e.aux).1 (pair e.aux).2) := by
  let I := (zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)
  refine I.isOraclePPTOn_lowerWith_queryIgnore
    (q := fun e : EnvParam => .inl (.inl (0, .prove (pair e.aux).1 (pair e.aux).2)))
    (ComputableInPolyTime.const (I.channel (.inl (.inl (0, .query))))) ?_ (by realize_ppt)
    (isOraclePPTOn_zkSplitTail hsched hpair)
  exact (computable_proveQuery hpair (by realize_ppt)).encoding_comp

/-- The request cost of the split experiment has a polynomial-time computable bound. -/
private theorem exists_cost_zkSplitProgram :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        ((zkSessionInterface decX decW net).sum (zkSessionInterface decX decW net)).requestCost
        (zkSplitProgram sched κ (pair z).1 (pair z).2) (B (κ, z)) := by
  let party := zkPartyPort decX decW
  obtain ⟨B, hB, hcost⟩ := hsched.cost
  let first (x : ℕ × List Bool) := (party.query (0, .prove (pair x.2).1 (pair x.2).2)).length + 1
  let last := (party.query (1, .query)).length + 1
  have hfirst : ComputableInPolyTime first (encProd encUnary encBits) encUnary := by
    have h := (computable_proveQuery (decX := decX) (decW := decW) hpair
      (ComputableInPolyTime.snd encUnary encBits)).encoding_comp
    realize_ppt [first]
  refine ⟨fun x => first x + (B (x.1, encX (pair x.2).1) + (last + 0)), by realize_ppt,
    fun κ z => ?_⟩
  refine (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (Sum.inl _)))).bind fun _ => ?_
  have hs := hcost κ (encX (pair z).1)
  rw [decX.decode_enc] at hs
  exact hs.bind fun _ => (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl _)))).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0

end Programs

/-! ### The two distinguishers are efficient -/

section Environments

variable [DecidableEq X] {decX : Decoder encX} {decW : Decoder encW} {net : WordPort NQ NR}
  {sched : ZKSchedule X W NQ NR}

/-- The corrupted-verifier environment that reads the statement and the witness from its auxiliary
word is strict PPT and has a polynomial-time computable request cost. -/
theorem isPPT_corruptVerifierEnv {π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR}
    (hπ : π.IsPPT (zkPartyPort decX decW) net) (hsched : sched.IsEfficient decX decW net)
    {pair : List Bool → X × W} (hpair : ComputableInPolyTime pair encBits (encProd encX encW)) :
    Environment.IsPPT (fun κ z => corruptVerifierEnv π sched (pair z).1 (pair z).2 κ z)
        (zkPartyPort decX decW) (WordPort.sum (zkPartyPort decX decW) net) ∧
      HasPolyRequestCost (zkPartyPort decX decW)
        (WordPort.sum (zkPartyPort decX decW) net)
        (fun κ z => corruptVerifierEnv π sched (pair z).1 (pair z).2 κ z) := by
  have hr : Protocol.IsPPT (fun κ C => corruptRouter C (π κ C)) (zkPartyPort decX decW)
      (WordPort.sum (zkPartyPort decX decW) net) :=
    hπ.corruptRouter (WordPort.computable_partyIndex _)
  have hM := Machine.IsPPTFamily.absorbRight (i₁ := zkSessionInterface decX decW net) hr
  have hcost := exists_cost_zkSplitProgram hsched hpair
  let Z : ℕ → List Bool → _ := fun κ z => zkSplitProgram sched κ (pair z).1 (pair z).2
  obtain ⟨cap, hcap, hreach⟩ := hM.replyCapOn_of_cost {0} Z hcost
  obtain ⟨B, hB, hle⟩ := hcost
  exact ⟨Machine.isOraclePPTOn_lowerWith_link_of_reachable (Z := Z)
      (isOraclePPTOn_zkSplitProgram hsched hpair) hM {0} cap hcap hreach,
    B, hB, fun κ z => Machine.isCostBounded_link_absorbRight (fun _ => le_rfl) _ (hle κ z)⟩

/-- The stage of the corrupted-prover environment in front of `fzk`. -/
private def simulatedProverStage (S₁ : ZKSim X W NQ NR) (sched : ZKSchedule X W NQ NR)
    (w₀ : W) (κ : ℕ) (x : X) :
    ProbOracleComp (zkSessionSpec X W NQ NR ⊕ₒ protocolSpec 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W)) (RoutedNetR (ZKOutput X) (Option X)))
      Bool :=
  (Machine.liftRight (zkSessionSpec X W NQ NR) (liftAdversary (S₁ κ {1}))).link
    (Machine.swapProgram (zkSplitProgram sched κ x w₀))

private theorem corruptProverEnv_eq (S₁ : ZKSim X W NQ NR) (w₀ : W) (κ : ℕ) (x : X)
    (z : List Bool) :
    corruptProverEnv S₁ sched w₀ x κ z =
      ((corruptRouter {1} ((fzk fun (_ : W) (_ : X) => True).toProtocol κ {1})).absorbRight
        (zkSessionSpec X W NQ NR)).link (simulatedProverStage S₁ sched w₀ κ x) :=
  (Machine.link_absorbLeft_eq_swap _ _).trans (Machine.link_absorbRight_comp _ _ _)

private theorem simulatedProverStage_eq (S₁ : ZKSim X W NQ NR) (w₀ : W) (κ : ℕ) (x : X) :
    ∃ k : (S₁ κ {1}).State → Option (ZKOutput X) → _, simulatedProverStage S₁ sched w₀ κ x =
      ProbOracleComp.sample (S₁ κ {1}).init >>= fun s =>
        ProbOracleComp.query (.inr (.inl (0, .prove x w₀))) >>= k s := by
  refine ⟨fun s r => Prod.fst <$> (Machine.liftRight (zkSessionSpec X W NQ NR)
    (liftAdversary (S₁ κ {1}))).runFrom (Machine.swapProgram (zkSplitTail sched κ x)) s, ?_⟩
  rfl

/-- The replies of the internally run `fzk` are bounded along the corrupted-prover environment: its
first message records `x`. -/
private theorem replyCapOn_fzk_simulatedProverStage (S₁ : ZKSim X W NQ NR) (w₀ : W)
    {st : List Bool → X} (hst : ComputableInPolyTime st encBits encX) :
    Computational.ReplyCapOn
      (fun κ C => (corruptRouter C ((fzk fun (_ : W) (_ : X) => True).toProtocol κ C)).absorbRight
        (zkSessionSpec X W NQ NR))
      (zkSessionInterface decX decW net)
      ((zkSessionInterface decX decW net).sum (WordInterface.exec (zkPartyPort decX decW)
        (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))))
      {1} (fun κ z => simulatedProverStage S₁ sched w₀ κ (st z)) := by
  let I := zkSessionInterface decX decW net
  obtain ⟨bound, hpoly, hle⟩ := WordInterface.exists_polyBounded_reply_take (n := 2) I
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  let param : EnvParam → PPTParam 2 := fun e => ⟨e.secParam, e.replyBound, {1}⟩
  let cap (e : EnvParam) :=
    c * ((encPPTParam 2 (param e)).length + 1) ^ d + (encX (st e.aux)).length + 2
  refine ⟨cap, by realize_ppt [cap, param], fun e State oracle sO s0 hs0 => ?_⟩
  obtain ⟨k, hk⟩ := simulatedProverStage_eq (sched := sched) S₁ w₀ e.secParam (st e.aux)
  simp only [hk]
  refine RepliesFitOn.bind_sample_iff.mpr fun s _ => ?_
  obtain rfl : s0 = ({} : ZKWitnessState X W) :=
    PMF.mem_support_pure_iff _ _ |>.mp (ProbComp.eval_pure (α := ZKWitnessState X W) _ ▸ hs0)
  have hfirst : (((corruptRouter {1} ((fzk fun _ _ => True).toProtocol e.secParam {1})).absorbRight
      (zkSessionSpec X W NQ NR)).handle (.inr (.inl (0, .prove (st e.aux) w₀)))).run
      ({} : ZKWitnessState X W) = pure (none, { proved := some (st e.aux, w₀) }) := rfl
  refine .query (fun y hy => ?_) (fun y hy => ?_) <;>
    rw [hfirst, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hy <;> rw [hy]
  · exact Nat.zero_le _
  refine RepliesFitOn.of_inv _ I _ e.replyBound (cap e)
    (fun t : ZKWitnessState X W => t.proved = some (st e.aux, w₀)) (fun
    | .inl q, t, y, ht, hy => by
      obtain ⟨r, hr, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp
        ((ProbOracleComp.lowerWith_bind I _ (ProbOracleComp.query q) fun r => pure (r, t)) ▸ hy)
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure (ProbOracleComp.lowerWith_pure .. ▸ hret)
      obtain ⟨u, hu, rfl⟩ := I.exists_word_of_mem_support_lowerWith_query _ q hr
      exact ⟨((List.take_of_length_le hu ▸ hle (param e) q u).trans (hcd _)).trans
        (by dsimp only [cap]; omega), ht⟩
    | .inr q, t, y, ht, hy => by
      have hstep := (corruptRouter_fzk_step (decX := decX) (decW := decW) (fun _ _ => True) {1}
        e.secParam 0 q t (mem_support_lowerWith_empty_of_mem_closeProgram 0 _
          ((ProbOracleComp.support_sample _).subset (ProbOracleComp.lowerWith_sample .. ▸
            hy)))).2 _ _ ht
      exact ⟨hstep.1.trans (by dsimp only [cap]; omega), hstep.2⟩) oracle _ _ rfl _

/-- The corrupted-prover environment that reads the statement from its auxiliary word is strict PPT
and has a polynomial-time computable request cost, for every strict-PPT simulator inside it. -/
theorem isPPT_corruptProverEnv {S₁ : ZKSim X W NQ NR}
    (hS : S₁.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
      (WordPort.sum (zkPartyPort decX decW) net))
    (hsched : sched.IsEfficient decX decW net) (w₀ : W) {st : List Bool → X}
    (hst : ComputableInPolyTime st encBits encX) :
    Environment.IsPPT (fun κ z => corruptProverEnv S₁ sched w₀ (st z) κ z)
        (zkPartyPort decX decW) (WordPort.sum (zkPartyPort decX decW) net) ∧
      HasPolyRequestCost (zkPartyPort decX decW)
        (WordPort.sum (zkPartyPort decX decW) net)
        (fun κ z => corruptProverEnv S₁ sched w₀ (st z) κ z) := by
  let I := zkSessionInterface decX decW net
  have hpair : ComputableInPolyTime (fun z => (st z, w₀)) encBits (encProd encX encW) := by
    realize_ppt
  let Z₁ : ℕ → List Bool → _ := fun κ z => Machine.swapProgram (zkSplitProgram sched κ (st z) w₀)
  obtain ⟨B, hB, hle0⟩ := exists_cost_zkSplitProgram hsched hpair
  have hle : ∀ κ z, OracleComp.IsCostBounded (I.sum I).requestCost (Z₁ κ z) (B (κ, z)) :=
    fun κ z => Eq.mp (congrArg (OracleComp.IsCostBounded · _ _) (by
      funext q; rcases q with _ | _ | _ <;> rfl)) (Machine.isCostBounded_swapProgram (hle0 κ z))
  have hM₁ := Machine.IsPPTFamily.liftRight (iL := I)
    (Adversary.IsPPT.liftAdversary (party := zkPartyPort decX decW) hS)
  obtain ⟨cap₁, hcap₁, hreach₁⟩ := hM₁.replyCapOn_of_cost {1} Z₁ ⟨B, hB, hle⟩
  have hstage := Machine.isOraclePPTOn_lowerWith_link_of_reachable (Z := Z₁)
    (Machine.isOraclePPTOn_lowerWith_swapProgram (isOraclePPTOn_zkSplitProgram hsched hpair)
      (by realize_ppt)) hM₁ {1} cap₁ hcap₁ hreach₁
  have hM := Machine.IsPPTFamily.absorbRight (i₁ := I) (((fzk_isPPT decX decW (fun _ _ => True)
    (by simpa using ComputableInPolyTime.const true)).toProtocol).corruptRouter
    (WordPort.computable_partyIndex _))
  obtain ⟨cap, hcap, hreach⟩ := replyCapOn_fzk_simulatedProverStage (sched := sched) (decX := decX)
    (decW := decW) (net := net) S₁ w₀ hst
  exact ⟨(Machine.isOraclePPTOn_lowerWith_link_of_reachable (Z := fun κ z =>
      simulatedProverStage S₁ sched w₀ κ (st z)) hstage hM {1} cap hcap hreach).of_eq fun e =>
      congrArg _ (corruptProverEnv_eq S₁ w₀ e.secParam (st e.aux) e.aux).symm,
    B, hB, fun κ z => by
      dsimp only [corruptProverEnv]
      rw [Machine.link_absorbLeft_eq_swap]
      exact Machine.isCostBounded_link_absorbRight (fun _ => le_rfl) _ (hle κ z)⟩

end Environments

/-! ### The extractor is efficient -/

/-- The final state of the inner machine of a composition, by linking the outer machine to the
program. -/
private theorem comp_finalState {ιJ ιE : Type} {J : ιJ → Type} {E : ιE → Type} {α γ : Type}
    (A : Machine J E) (P : Machine OracleSpec.empty J) (program : ProbOracleComp E α)
    (f : P.State → γ) :
    (do
      let s ← P.init
      let r ← Machine.closeProgram (P.runFrom (A.link program) s)
      return f r.2) = (do
      let s ← (A.comp P).init
      let r ← Machine.closeProgram ((A.comp P).runFrom program s)
      return f r.2.2 : ProbComp γ) := by
  have hinit (g : A.State × P.State → ProbComp γ) : (A.comp P).init >>= g =
      P.init >>= fun sP => A.init >>= fun sA => g (sA, sP) := by
    change (P.init >>= fun sP => A.init >>= fun sA => pure (sA, sP)) >>= g = _
    simp only [bind_assoc, pure_bind]
  refine .trans (bind_congr fun sP => ?_) (hinit _).symm
  dsimp only [Machine.link]
  rw [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeProgram_bind,
    Machine.closeProgram_map, Machine.closeProgram_sample, bind_assoc, bind_map_left]
  refine bind_congr fun sA => ?_
  rw [Machine.runFrom_map, Machine.closeProgram_map, bind_map_left]
  have h : Machine.closeProgram ((A.comp P).runFrom program (sA, sP)) =
      Equiv.prodAssoc _ _ _ <$> Machine.closeProgram (P.runFrom (A.runFrom program sA) sP) :=
    (congrArg _ (Machine.runFrom_comp A P program sA sP)).trans (Machine.closeProgram_map _ _)
  exact ((congrArg (· >>= fun r => pure (f r.2.2)) h).trans (bind_map_left _ _ _)).symm

section Extractor

variable [DecidableEq X] {decX : Decoder encX} {decW : Decoder encW} {net : WordPort NQ NR}
  {sched : ZKSchedule X W NQ NR}

omit [DecidableEq X] in
private theorem computable_provedWitness :
    ComputableInPolyTime (fun w => ((zkWitnessStateDecoder decX decW).decode w).proved.map Prod.snd)
      encBits (encSilentOption encW) := by
  have h₁ : ComputableInPolyTime (fun s : ZKWitnessState X W => zkWitnessStateEquiv X W s)
      (encZKWitnessState encX encW)
      (encProd encBool (encProd encBool (encSilentOption (encProd encX encW)))) :=
    .of_eq fun _ => rfl
  have h₂ : ComputableInPolyTime (fun p : Bool × Bool × Option (X × W) => p.2.2.map Prod.snd)
      (encProd encBool (encProd encBool (encSilentOption (encProd encX encW))))
      (encSilentOption encW) := by realize_ppt
  exact (h₂.comp h₁).comp (zkWitnessStateDecoder decX decW).computableInPolyTime

/-- The extractor is strict PPT in the encoded statement when both simulators are strict PPT, the
relation is decidable in polynomial time, and the schedule is efficient. -/
theorem isPPT_extractWitness {R : W → X → Prop} [∀ w x, Decidable (R w x)]
    (hR : ComputableInPolyTime (fun p : W × X => decide (R p.1 p.2)) (encProd encW encX) encBool)
    {S₁ S₀ : ZKSim X W NQ NR}
    (hS₁ : S₁.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
      (WordPort.sum (zkPartyPort decX decW) net))
    (hS₀ : S₀.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
      (WordPort.sum (zkPartyPort decX decW) net))
    (hsched : sched.IsEfficient decX decW net) (w₀ : W) {st : List Bool → X}
    (hst : ComputableInPolyTime st encBits encX) :
    IsPPT (encSilentOption encW) fun κ z => extractWitness R S₁ S₀ sched w₀ κ (st z) := by
  obtain ⟨certF, hcodec⟩ := exists_fzk_pptCertificate decX decW R hR
  let cert : PPTCertificate (fun κ C => corruptRouter C ((fzk R).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (zkPartyPort decX decW)
        (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))) :=
    certF.toProtocol.routeCorrupt (WordPort.computable_partyIndex _)
  obtain ⟨hEnv, hCost⟩ := isPPT_corruptProverEnv hS₁ hsched w₀ hst
  have hcap := execCap_fzk_of_cost (decX := decX) (decW := decW) R hS₀ {0} _ hCost
  have hZ := hEnv.absorbAdversary_of_reachable hS₀ {0} hcap.1
  refine (Machine.isPPT_finalState_of_reachable hZ cert {0} hcap.2
    (computable_provedWitness (decX := decX) (decW := decW))).congr fun κ z => ?_
  have hout (s : ZKWitnessState X W) : ((zkWitnessStateDecoder decX decW).decode
      ((cert.codec κ {0}).enc s)).proved.map Prod.snd = s.proved.map Prod.snd := by
    change ((zkWitnessStateDecoder decX decW).decode (certF.stateCodec.enc s)).proved.map _ = _
    rw [hcodec]
    exact congrArg (fun s : ZKWitnessState X W => s.proved.map Prod.snd)
      ((zkWitnessStateDecoder decX decW).decode_enc s)
  refine congrArg ProbComp.eval ?_
  refine .trans ?_ (comp_finalState (liftAdversary (S₀ κ {0}))
    (corruptRouter {0} ((fzk R).toProtocol κ {0})) (corruptProverEnv S₁ sched w₀ (st z) κ z)
    fun s : ZKWitnessState X W => s.proved.map Prod.snd)
  exact bind_congr fun s => bind_congr fun r => congrArg pure (hout r.2)

end Extractor

/-! ### The impossibility theorem -/

/-- Finding a witness for the statement of a pair drawn by `Gen` is hard for uniform strict-PPT
algorithms that see only the encoded statement. -/
@[expose] def WitnessHard (R : W → X → Prop) [∀ w x, Decidable (R w x)] (encX : X ↪ List Bool)
    (encW : W ↪ List Bool) (Gen : ℕ → ProbComp (X × W)) : Prop :=
  ∀ F : ℕ → List Bool → ProbComp (Option W), IsPPT (encSilentOption encW) F →
    Negligible fun κ => Game.succProbability (Game.witnessSearch (Gen κ).eval Prod.fst
      (fun p o => o.any fun w => decide (R w p.1)) fun x => F κ (encX x))

private example (G : ℕ → ProbComp (Bool × Bool)) :
    WitnessHard (fun _ _ => False) encBool encBool G ∧
      ¬ WitnessHard (fun (_ _ : Bool) => True) encBool encBool fun _ => pure (false, false) :=
  ⟨fun _ _ => by simp [Game.succProbability_witnessSearch_eq_zero fun _ _ (o : Option Bool) =>
      o.elim rfl fun _ => rfl], fun h => by
    have hw := Game.witnessSearch_eq_pure_true (setup := PMF.pure (false, false)) (pub := Prod.fst)
      (Hard := fun _ (o : Option Bool) => o.any fun _ => decide True)
      (solver := fun _ => pure (some false)) (fun _ => some false) (by simp) (by simp)
    have h0 := h _ (ComputableInPolyTime.const (some false)).isPPT 0
    simp only [ProbComp.eval_pure, hw] at h0
    simp [Game.succProbability] at h0⟩

section Main

variable [DecidableEq X] {decX : Decoder encX} {decW : Decoder encW} {net : WordPort NQ NR}
  {sched : ZKSchedule X W NQ NR}

/-- The corrupted-verifier environment that reads an encoded pair from its auxiliary word. -/
@[expose] def pairVerifierEnv (decX : Decoder encX) (decW : Decoder encW)
    (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR) (sched : ZKSchedule X W NQ NR) :
    ZKEnvironment X W NQ NR := fun κ z =>
  corruptVerifierEnv π sched ((Decoder.pair decX decW).decode z).1
    ((Decoder.pair decX decW).decode z).2 κ z

/-- The corrupted-prover environment that reads an encoded statement from its auxiliary word. -/
@[expose] def statementProverEnv (decX : Decoder encX) (S₁ : ZKSim X W NQ NR)
    (sched : ZKSchedule X W NQ NR) (w₀ : W) : ZKEnvironment X W NQ NR := fun κ z =>
  corruptProverEnv S₁ sched w₀ (decX.decode z) κ z

/-- **Asymptotic extraction bound for fixed simulators.** Let `S1` and `S0` be strict-PPT
simulators for a corrupted verifier and a corrupted prover, and let the real and ideal executions of
the two environments be computationally close. If witnesses for `Gen` are hard to find, the split
acceptance probability is negligible. -/
theorem negligible_zkSplitGame_of_close {R : W → X → Prop} [∀ w x, Decidable (R w x)]
    (hR : ComputableInPolyTime (fun p : W × X => decide (R p.1 p.2)) (encProd encW encX) encBool)
    {π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR} {S₁ S₀ : ZKSim X W NQ NR}
    (hS₁ : S₁.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
      (WordPort.sum (zkPartyPort decX decW) net))
    (hS₀ : S₀.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
      (WordPort.sum (zkPartyPort decX decW) net))
    (hsched : sched.IsEfficient decX decW net) {Gen : ℕ → ProbComp (X × W)}
    (hGen : IsPPTOn encUnary (encProd encX encW) Gen)
    (hvalid : ∀ κ, ∀ p ∈ (Gen κ).eval.support, R p.2 p.1) (hhard : WitnessHard R encX encW Gen)
    (w₀ : W)
    (close₁ : Computational.Close
      (exec π (dummyAdversary 2 _ _) {1} (pairVerifierEnv decX decW π sched))
      (exec (fzk R).toProtocol S₁ {1} (pairVerifierEnv decX decW π sched)))
    (close₀ : Computational.Close
      (exec π (dummyAdversary 2 _ _) {0} (statementProverEnv decX S₁ sched w₀))
      (exec (fzk R).toProtocol S₀ {0} (statementProverEnv decX S₁ sched w₀))) :
    Negligible fun κ => Game.succProbability
      ((Gen κ).eval.bind fun q => zkSplitGame π sched κ q.1 q.2) := by
  let dec := (Decoder.pair decX decW).decode
  let Z₁ := pairVerifierEnv decX decW π sched
  let Z₀ := statementProverEnv decX S₁ sched w₀
  let G₁ : Computational.Sampler := fun κ => encProd encX encW <$> Gen κ
  let G₀ : Computational.Sampler := fun κ => (fun q => encX q.1) <$> Gen κ
  have adv₁ := close₁ G₁ (isPPTOn_iff_encoded.mp hGen)
  have adv₀ := close₀ G₀ (hGen.map (by realize_ppt))
  have hF := hhard _ (isPPT_extractWitness hR hS₁ hS₀ hsched w₀ decX.computableInPolyTime)
  refine negligible_of_le ((hF.add adv₀).add adv₁) fun κ => ?_
  have hdec (q : X × W) : dec (encProd encX encW q) = q := (Decoder.pair decX decW).decode_enc q
  have hreal : Computational.sampled (exec π (dummyAdversary 2 _ _) {1} Z₁) G₁ κ =
      (Gen κ).eval.bind fun q => zkSplitGame π sched κ q.1 q.2 := by
    simp only [Computational.sampled, G₁, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun q => ?_)
    refine (eval_exec_corruptVerifierEnv π sched (dec (encProd encX encW q)).1
      (dec (encProd encX encW q)).2 κ (encProd encX encW q)).trans ?_
    rw [hdec]
  have hmid : Computational.sampled (exec (fzk R).toProtocol S₁ {1} Z₁) G₁ κ =
      Computational.sampled (exec π (dummyAdversary 2 _ _) {0} Z₀) G₀ κ := by
    simp only [Computational.sampled, G₁, G₀, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun q hq => ?_
    refine (eval_exec_fzk_corruptVerifierEnv R π S₁ sched w₀ (x := (dec (encProd encX encW q)).1)
      (w := (dec (encProd encX encW q)).2) ((hdec q).symm ▸ hvalid κ q hq) κ _ (encX q.1)).trans ?_
    change _ = (exec π _ {0} (corruptProverEnv S₁ sched w₀ (decX.decode (encX q.1))) κ _).eval
    rw [hdec, decX.decode_enc]
  have hideal : Game.succProbability
      (Computational.sampled (exec (fzk R).toProtocol S₀ {0} Z₀) G₀ κ) ≤
      Game.succProbability (Game.witnessSearch (Gen κ).eval Prod.fst
        (fun p o => o.any fun w => decide (R w p.1)) fun x =>
          extractWitness R S₁ S₀ sched w₀ κ (decX.decode (encX x))) := by
    simp only [Computational.sampled, G₀, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    exact Game.succProbability_bind_mono_on_support _ fun q hq => by
      refine (succProbability_ideal_corruptProverEnv_le R S₁ S₀ sched w₀
        (decX.decode (encX q.1)) κ (encX q.1)).trans_eq ?_
      simp only [decX.decode_enc]
      exact congrArg Game.succProbability ((ProbComp.eval_map _ _).symm.trans
        (congrArg ProbComp.eval (bind_pure_comp _ _).symm))
  rw [← hreal]
  refine (Game.succProbability_le_add_of_advantage_le le_rfl).trans (add_le_add ?_ le_rfl)
  rw [hmid]
  exact (Game.succProbability_le_add_of_advantage_le le_rfl).trans (add_le_add hideal le_rfl)

/-- **Plain-model UC zero knowledge for a hard relation is not complete.** Suppose a strict-PPT
protocol `pi` UC-emulates witness-submission zero knowledge `fzk R` in the computational model, and
finding witnesses for the statements drawn by `Gen` is hard. Then for every efficient schedule of
messages between two independent sessions of `pi`, the verifier accepts only with negligible
probability.

The source profile must admit the dummy adversary and every strict-PPT environment with a
polynomial-time computable request cost. No reply-cap condition is required on the target
profile. -/
theorem negligible_zkSplitGame_of_emulatesOn {R : W → X → Prop} [∀ w x, Decidable (R w x)]
    (hR : ComputableInPolyTime (fun p : W × X => decide (R p.1 p.2)) (encProd encW encX) encBool)
    {π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR} (hπ : π.IsPPT (zkPartyPort decX decW) net)
    (hsched : sched.IsEfficient decX decW net) {Gen : ℕ → ProbComp (X × W)}
    (hGen : IsPPTOn encUnary (encProd encX encW) Gen)
    (hvalid : ∀ κ, ∀ p ∈ (Gen κ).eval.support, R p.2 p.1) (hhard : WitnessHard R encX encW Gen)
    {p : Computational.Profile 2 (ZKInput X W) (ZKOutput X) NQ NR
      (RoutedNetQ 2 (ZKInput X W) NQ) (RoutedNetR (ZKOutput X) NR)}
    {t : Computational.Profile 2 (ZKInput X W) (ZKOutput X) (ZKWitnessBackdoor X W) (Option X)
      (RoutedNetQ 2 (ZKInput X W) NQ) (RoutedNetR (ZKOutput X) NR)}
    (hdummy : p.Eligible (WordPort.sum (zkPartyPort decX decW) net) (dummyAdversary 2 _ _))
    (htests : ∀ C Z, Z.IsPPT (zkPartyPort decX decW) (WordPort.sum (zkPartyPort decX decW) net) →
      HasPolyRequestCost (zkPartyPort decX decW) (WordPort.sum (zkPartyPort decX decW) net) Z →
      p.Tests (zkPartyPort decX decW) (WordPort.sum (zkPartyPort decX decW) net)
        (dummyAdversary 2 _ _) C Z)
    (htnet : t.network = WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
    (hemu : Computational.EmulatesOn (zkPartyPort decX decW)
      (WordPort.sum (zkPartyPort decX decW) net) p t π (fzk R).toProtocol) :
    Negligible fun κ => Game.succProbability
      ((Gen κ).eval.bind fun q => zkSplitGame π sched κ q.1 q.2) := by
  obtain ⟨S, hw⟩ := hemu _ hdummy
  have hS : S.IsPPT (WordPort.sum (zkPartyPort decX decW) (zkWitnessBackPort decX decW))
      (WordPort.sum (zkPartyPort decX decW) net) := htnet ▸ hw.eligible.1
  obtain ⟨⟨_, w₀⟩, _⟩ := (Gen 0).eval.support_nonempty
  obtain ⟨h₁, c₁⟩ := isPPT_corruptVerifierEnv hπ hsched
    (Decoder.pair decX decW).computableInPolyTime
  obtain ⟨h₀, c₀⟩ := isPPT_corruptProverEnv hS hsched w₀ decX.computableInPolyTime
  exact negligible_zkSplitGame_of_close hR hS hS hsched hGen hvalid hhard w₀
    (hw.close {1} _ (htests {1} _ h₁ c₁)) (hw.close {0} _ (htests {0} _ h₀ c₀))

end Main

end Cslib.Crypto.Protocols.UC
