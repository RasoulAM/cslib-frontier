/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared echo-doubling separation helpers

Original library infrastructure (no cited theorem; related context: #10521), factoring the
repeated echo-doubling `IsOraclePPTOn` helper lemmas used across `GlobalSetupExecCut` and
`AdaptiveExecCut.Separations`. (`RepliesFitOn` echo-threshold and `ReplyCapOn` refutation helpers
live in `CslibFrontier.Crypto.Protocols.UC.PPT.ExecCutShared`.)

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_lowerWith_iterate`: strict oracle-PPT closure for
  bounded-growth `OracleComp.iterate` lowered over a `WordInterface`.
* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_echoLoop`: strict oracle-PPT closure for a
  `(κ + 1)`-round bitstring echo-feedback environment starting from `[true]`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Lowered `OracleComp.iterate` preserves `IsOraclePPTOn` under polynomial additive growth of the
encoded loop state. -/
theorem isOraclePPTOn_lowerWith_iterate {ιE α σ : Type} {E : ιE → Type}
    (iE : WordInterface E) {encIn : α ↪ List Bool} {encSt : σ ↪ List Bool}
    {lim count : α → ℕ} {init : α → σ} {step : α → σ → ProbOracleComp E σ} {growth : α → ℕ}
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encSt)
    (hstep : IsOraclePPTOn (encProd encIn encSt) encSt fun p =>
      ProbOracleComp.lowerWith iE (lim p.1) (step p.1 p.2))
    (hgrowth : PolyBounded (fun a => (encIn a).length) growth)
    (hle : ∀ a s s', s' ∈ OracleComp.support (ProbOracleComp.lowerWith iE (lim a) (step a s)) →
      (encSt s').length ≤ (encSt s).length + growth a) :
    IsOraclePPTOn encIn encSt fun a =>
      ProbOracleComp.lowerWith iE (lim a) (OracleComp.iterate (count a) (step a) (init a)) :=
  (IsOraclePPTOn.iterateWith_of_bounded_growth (stateEncoding := encSt)
    (step := fun a s => ProbOracleComp.lowerWith iE (lim a) (step a s))
    hcount hinit hstep hgrowth hle).of_eq fun _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate,
        OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]

/-- A `(κ + 1)`-round bitstring echo-feedback environment starting from `[true]` is strict oracle
PPT over `iE` whenever each lowered round queries channel `ch` via a polytime `mkReq` and extracts
the next state via a non-lengthening polytime `getRep`. -/
theorem isOraclePPTOn_echoLoop {ιE : Type} {E : ιE → Type} (iE : WordInterface E)
    (ch : iE.Channel) (mkReq getRep : List Bool → List Bool)
    (hreq : ComputableInPolyTime mkReq encBits encBits)
    (hrep : ComputableInPolyTime getRep encBits encBits)
    (hrepLe : ∀ u, (getRep u).length ≤ u.length)
    (step : List Bool → ProbOracleComp E (List Bool))
    (hstepEq : ∀ (b : ℕ) (w : List Bool), ProbOracleComp.lowerWith iE b (step w) =
      getRep <$> (List.take b <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool) (ch, mkReq w))) :
    IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith iE e.replyBound
        (OracleComp.iterate (e.secParam + 1) step [true] >>= fun _ => pure true) := by
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hstep := ((IsOraclePPTOn.query_take (Operation := iE.Channel) ch
    (hreq.comp (.snd encEnvParam encBits))
    (limit := fun p : EnvParam × List Bool => p.1.replyBound) (by fun_prop)).map hrep).of_eq
    fun p => (hstepEq p.1.replyBound p.2).symm
  refine ((isOraclePPTOn_lowerWith_iterate iE (encSt := encBits)
    (count := fun e : EnvParam => e.secParam + 1) (init := fun _ => [true])
    (step := fun _ => step) (by fun_prop) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length) (fun e w _ hnext => by
      rw [hstepEq, Functor.map_map] at hnext
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact ((hrepLe _).trans (List.length_take_le _ u)).trans (Nat.le_add_left _ _))).map
    (ComputableInPolyTime.const true)).of_eq fun _ => by
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        map_eq_bind_pure_comp, Function.comp_def]

end Cslib.Crypto.Protocols.UC
