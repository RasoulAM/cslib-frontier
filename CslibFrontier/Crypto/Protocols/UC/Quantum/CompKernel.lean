/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
import CslibFrontier.Crypto.Protocols.UC.Machine.Execution
import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-!
# Kernel simulation through quantum composition

A randomized state map for two outer machines extends to their compositions by keeping
the inner state fixed. The inner machine and the device together answer the outer
machine's calls. A step equality against every stateful oracle therefore applies to
that combined handler, even when the caller chooses the wires to lend adaptively.

## Main results

* `QMachine.run_comp_eq_of_kernel` proves equality of output laws for every common
  closed inner machine from a state kernel and a preserved invariant.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

open Cslib.Quantum

variable {O OH : Type} [Wires O] [Wires OH] {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LE : ιE → Type} {E : ιE → Type} {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
  [DecidableEq Ref] {α : Type}

/-- **Kernel intertwining through `comp`**, `QMachine.run_eq_of_kernel` for two machines with
imports `LI`/`I`, composed with every closed machine `H` answering those imports. Let `μ` send
each state of `M₂` to a distribution over states of `M₁`. Suppose that from every state `s` of `M₂`
satisfying `Inv`, drawing a state of `M₁` from `μ s` and running its activation has, against every
stateful oracle on the full port set `QPorts (O ⊕ LE q) LI I` (device operations and import calls
together), the law of running the activation of `M₂` and then drawing from `μ` at the new state
(`step`). Assume activations of `M₂` preserve `Inv` against every such oracle (`keep`) and that `μ`
carries the initial law of `M₂` to that of `M₁` (`init`). Then every program run against
`M₁.comp H` and `M₂.comp H` has the same law, for every closed `H`. -/
theorem run_comp_eq_of_kernel (M₁ M₂ : QMachine O LI I LE E)
    (Inv : M₂.State → Prop) (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LI I x)) (t : τ),
      (μ s).bind (fun s₁ => ProbOracleComp.runWith oracle ((M₁.handle q).run s₁) t) =
        (ProbOracleComp.runWith oracle ((M₂.handle q).run s) t).bind fun ((r, s'), t') =>
          (μ s').map fun s₁ => ((r, s₁), t'))
    (keep : M₂.Preserves Inv)
    (init : M₁.init.eval = M₂.init.eval.bind μ) (hinit : ∀ s ∈ M₂.init.eval.support, Inv s)
    (H : QMachine OH (fun _ : Empty => Empty) OracleSpec.empty LI I)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M₁.comp H).run Z ρ = (M₂.comp H).run Z ρ := by
  refine run_eq_of_kernel (M₁.comp H) (M₂.comp H) (fun st => Inv st.1)
    (fun st => (μ st.1).map (·, st.2)) ?_
    (fun q st hst _ o t r s' t' hx => keep.comp H q st hst o t ((r, s'), t') hx)
    ?_ (fun st hst => hinit st.1 (mem_support_comp_init_fst M₂ H hst)) Z ρ
  · rintro q ⟨s, h⟩ hs τ o t
    rw [PMF.bind_map, comp_handle_run_below, ProbOracleComp.runWith_map,
      Machine.runWith_runFrom, PMF.map_comp, PMF.bind_map]
    conv =>
      lhs
      arg 2
      ext x
      rw [Function.comp_apply, comp_handle_run_below, ProbOracleComp.runWith_map,
        Machine.runWith_runFrom, PMF.map_comp]
    dsimp only
    rw [← PMF.map_bind, step q s hs, PMF.map_bind]
    refine congrArg _ (funext fun ⟨⟨r, s'⟩, h', t'⟩ => ?_)
    rw [Function.comp_apply, PMF.map_comp, PMF.map_comp]
    rfl
  · rw [comp_init_eval, comp_init_eval, init, PMF.bind_bind]
    refine congrArg _ (funext fun sH => ?_)
    rw [PMF.bind_map, PMF.map_bind]
    rfl

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
