/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Reply Caps for Composed Callers

`RepliesFitOn m iI iE b L oracle prog s₀ s` states that every reply of the machine `m` along the
typed execution of `prog` fits in `L` bits. This module gives rules that prove such a bound for a
composed caller one activation at a time. They apply when the caller has no request-cost bound of
its own, for example because it forwards replies.

All rules quantify over supported outcomes. They are statements about lengths and carry no
security claim (and `Computational.protocolCap_of_eval_exec_eq` reuses the given cap verbatim).

## Main definitions

* `Cslib.Crypto.Protocols.UC.RepliesFitPost`: Hoare triple that combines `RepliesFitOn` for every
  import oracle with a postcondition on supported outcomes.
* `Cslib.Crypto.Protocols.UC.ActivationBounds`: reply-length and state-growth bounds for every
  activation of a machine, relative to a state size measure.

## Main results

* `Cslib.Crypto.Protocols.UC.RepliesFitOn.bind`: bind rule along the supported outcomes of
  `Machine.runFrom`.
* `Cslib.Crypto.Protocols.UC.repliesFitOn_query_iff`,
  `Cslib.Crypto.Protocols.UC.repliesFitOn_query_pure_iff`: inversion rules for `RepliesFitOn` on
  a bind after a single query (general and deterministic step).
* `Cslib.Crypto.Protocols.UC.RepliesFitOn.of_eval_run_eq`: transport `RepliesFitOn` between closed
  machines (`OracleSpec.empty`) with identical output distributions on all `Bool`-valued programs.
* `Cslib.Crypto.Protocols.UC.Computational.protocolCap_of_eval_exec_eq`: transport
  `Computational.ProtocolCap` between two protocols with identical evaluated `dummyAdversary`
  execution laws at the same corruption set.
* `Cslib.Crypto.Protocols.UC.RepliesFitPost.pure`, `Cslib.Crypto.Protocols.UC.RepliesFitPost.query`,
  `Cslib.Crypto.Protocols.UC.RepliesFitPost.bind`,
  `Cslib.Crypto.Protocols.UC.RepliesFitPost.sample_bind`,
  `Cslib.Crypto.Protocols.UC.RepliesFitPost.mono`, `Cslib.Crypto.Protocols.UC.RepliesFitPost.map`,
  `Cslib.Crypto.Protocols.UC.RepliesFitPost.pi_const`:
  rules for the Hoare triple.
* `Cslib.Crypto.Protocols.UC.ActivationBounds.query_fits`: one call to a machine with
  `ActivationBounds`.
* `Cslib.Crypto.Protocols.UC.RepliesFitPost.runFrom_comp_of_inv`: both reply caps of a composition
  `W.comp P` along a caller of bounded request cost, from an invariant that relates the remaining
  cost to both machine states.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.isPPT_comp_of_repliesFitPost`: strict PPT of a
  composition `A.comp D` over a closed callee `D` (`OracleSpec.empty`) when each activation of `A`
  satisfies a `RepliesFitPost` bound with at most `k` callee-growth steps and reachable `A`-states
  survive truncating callee replies to a constant length `b₀`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- `RepliesFitOn` for `prog >>= k`: `prog` fits, and `k` fits from every machine and oracle state
supported after running `prog`. -/
theorem RepliesFitOn.bind {ιI ιE α β State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {prog : ProbOracleComp E α} {k : α → ProbOracleComp E β} {s₀ : m.State} {s : State}
    (hprog : RepliesFitOn m iI iE b L oracle prog s₀ s)
    (hk : ∀ a s₁ s', ((a, s₁), s') ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b (m.runFrom prog s₀)) s).support →
      RepliesFitOn m iI iE b L oracle (k a) s₁ s') :
    RepliesFitOn m iI iE b L oracle (prog >>= k) s₀ s := by
  induction hprog with
  | pure a s₀ s => exact hk a s₀ s (by simp)
  | @coin j cont s₀ s next ih =>
    refine .coin fun a => ih a fun c s₁ s' hy => hk c s₁ s' ?_
    change ((c, s₁), s') ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI b
      (m.runFrom (ProbOracleComp.sample (ProbComp.unifFin j) >>= cont) s₀)) s).support
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff]
    exact ⟨(a, s), by simp [ProbComp.eval_unifFin], hy⟩
  | @query q cont s₀ s fits next ih =>
    refine .query fits fun x hx => ih x hx fun c s₁ s' hy => hk c s₁ s' ?_
    change ((c, s₁), s') ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI b
      (m.runFrom (ProbOracleComp.query q >>= cont) s₀)) s).support
    rw [Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff]
    exact ⟨x, hx, hy⟩

/-- Inversion characterization of `RepliesFitOn` on a bind after a single query. -/
theorem repliesFitOn_query_iff {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 : m.State} {sO : State} :
    RepliesFitOn m iI iE b L o (ProbOracleComp.query q >>= cont) s0 sO ↔
      ∀ (r : E q) (s1 : m.State) (t : State),
        ((r, s1), t) ∈ (ProbOracleComp.runWith o
            (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) sO).support →
          (iE.reply q r).length ≤ L ∧ RepliesFitOn m iI iE b L o (cont r) s1 t := by
  refine ⟨fun h => ?_, fun h => .query (fun ⟨⟨r, s1⟩, t⟩ hx => (h r s1 t hx).1)
    (fun ⟨⟨r, s1⟩, t⟩ hx => (h r s1 t hx).2)⟩
  generalize hp : (ProbOracleComp.query q >>= cont) = p at h
  cases h with
  | pure _ _ _ | coin _ => cases hp
  | query hf hn =>
    cases hp
    exact fun r s1 t hx => ⟨hf ((r, s1), t) hx, hn ((r, s1), t) hx⟩

/-- Inversion characterization of `RepliesFitOn` on a bind after a deterministic query step. -/
theorem repliesFitOn_query_pure_iff {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 s1 : m.State} {r : E q} {sO : State}
    (heq : (m.handle q).run s0 = pure (r, s1)) :
    RepliesFitOn m iI iE b L o (ProbOracleComp.query q >>= cont) s0 sO ↔
      (iE.reply q r).length ≤ L ∧ RepliesFitOn m iI iE b L o (cont r) s1 sO := by
  rw [repliesFitOn_query_iff, heq, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  constructor
  · intro h
    exact h r s1 sO ((PMF.mem_support_pure_iff _ _).mpr rfl)
  · intro h r' s1' t' hy
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq, Prod.mk.injEq] at hy
    rcases hy with ⟨⟨rfl, rfl⟩, rfl⟩
    exact h

private def checkFits {ιE : Type} {E : ιE → Type} (iE : WordInterface E) (L : ℕ) {α : Type} :
    ProbOracleComp E α → ProbOracleComp E Bool
  | .pure _ => pure true
  | .liftBind (.inl k) cont =>
    ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => checkFits iE L (cont a)
  | .liftBind (.inr q) cont =>
    ProbOracleComp.query q >>= fun r =>
      if (iE.reply q r).length ≤ L then checkFits iE L (cont r) else pure false

private theorem repliesFitOn_iff_checkFits {ιE α State : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (iE : WordInterface E) (b L : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp E α) (s₀ : M.State) (sO : State) :
    RepliesFitOn M WordInterface.empty iE b L oracle prog s₀ sO ↔
      ∀ sF, (false, sF) ∉ (Machine.closeEval (M.runFrom (checkFits iE L prog) s₀)).support := by
  induction prog generalizing s₀ with
  | pure a =>
    simp only [checkFits, Machine.runFrom_pure, Machine.mem_support_closeEval_pure, Prod.mk.injEq,
      Bool.false_eq_true, false_and, not_false_eq_true, implies_true, iff_true]
    exact .pure a s₀ sO
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      simp only [checkFits, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
        Machine.mem_support_closeEval_bind, Machine.closeEval_sample, not_exists, not_and]
      refine ⟨fun h sF a _ => ?_, fun h => .coin fun a => (ih a s₀).mpr fun sF =>
        h sF a (by simp [ProbComp.eval_unifFin])⟩
      cases h with
      | coin next => exact (ih a s₀).mp (next a) sF
    | inr q =>
      simp only [checkFits, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.mem_support_closeEval_bind, not_exists, not_and, Prod.forall]
      constructor
      · intro h sF r s₁ hr
        cases h with
        | query hfit hnext =>
          have hx : ((r, s₁), sO) ∈ (ProbOracleComp.runWith oracle
              (ProbOracleComp.lowerWith WordInterface.empty b ((M.handle q).run s₀)) sO).support :=
            runWith_lowerWith_empty _ _ _ _ ▸
              (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, s₁), hr, rfl⟩
          simpa only [hfit _ hx, ↓reduceIte] using (ih r s₁).mp (hnext _ hx) sF
      · intro h
        have hfit : ∀ {r s₁}, (r, s₁) ∈ (Machine.closeEval ((M.handle q).run s₀)).support →
            (iE.reply q r).length ≤ L := fun {r s₁} hr => by
          by_contra hgt
          exact h s₁ r s₁ hr (by
            simp only [hgt, ↓reduceIte, Machine.runFrom_pure, Machine.mem_support_closeEval_pure])
        refine .query (fun x hx => ?_) (fun x hx => ?_) <;>
          rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx <;>
          rcases hx with ⟨⟨r, s₁⟩, hr, rfl⟩
        · exact hfit hr
        · exact (ih r s₁).mpr fun sF => by simpa only [hfit hr, ↓reduceIte] using h sF r s₁ hr

/-- Transport `RepliesFitOn` between two closed machines (`OracleSpec.empty`) that induce the same
output distribution on every `Bool`-valued caller program. -/
theorem RepliesFitOn.of_eval_run_eq {ιE α State : Type} {E : ιE → Type}
    {M₁ M₂ : Machine OracleSpec.empty E} {iE : WordInterface E} {b L : ℕ}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {prog : ProbOracleComp E α} {s₁ : M₁.State} {sO : State}
    (heq : ∀ p : ProbOracleComp E Bool, (M₁.run p).eval = (M₂.run p).eval)
    (hs₁ : s₁ ∈ M₁.init.eval.support)
    (h₂ : ∀ s₂ ∈ M₂.init.eval.support,
      RepliesFitOn M₂ WordInterface.empty iE b L oracle prog s₂ sO) :
    RepliesFitOn M₁ WordInterface.empty iE b L oracle prog s₁ sO := by
  refine (repliesFitOn_iff_checkFits M₁ iE b L oracle prog s₁ sO).mpr fun sF hF => ?_
  have hf : false ∈ (M₁.run (checkFits iE L prog)).eval.support := by
    rw [Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff]
    exact ⟨s₁, hs₁, (PMF.mem_support_map_iff _ _ _).mpr ⟨(false, sF), hF, rfl⟩⟩
  rw [heq, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hf
  obtain ⟨s₂, hs₂, hmap⟩ := hf
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨⟨_, sF'⟩, hF', hfst⟩ := hmap
  cases hfst
  exact (repliesFitOn_iff_checkFits M₂ iE b L oracle prog s₂ sO).mp (h₂ s₂ hs₂) sF' hF'

/-- Transport `Computational.ProtocolCap` between two protocols with identical evaluated
`dummyAdversary` execution laws at corruption set `C` (on empty auxiliary input, which suffices
because `Z'` ranges over all environments). -/
theorem Computational.protocolCap_of_eval_exec_eq {n : ℕ} {I O NQ NR Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {net : WordPort NQ NR}
    {π₁ π₂ : Protocol n I O NQ NR}
    {A : ExecAdversary n I O NQ NR Q R} {C : Finset (Fin n)} {Z : Environment n I O Q R}
    (heq : ∀ (Z' : Environment n I O (RoutedNetQ n I NQ) (RoutedNetR O NR)) (κ : ℕ),
      (exec π₁ (dummyAdversary n _ _) C Z' κ []).eval =
        (exec π₂ (dummyAdversary n _ _) C Z' κ []).eval)
    (h₂ : Computational.ProtocolCap party net π₂ A C Z) :
    Computational.ProtocolCap party net π₁ A C Z := by
  obtain ⟨cap, hcap, hfit⟩ := h₂
  refine ⟨cap, hcap, fun e State oracle sO s₁ hs₁ =>
    RepliesFitOn.of_eval_run_eq (fun p => ?_) hs₁ (hfit e State oracle sO)⟩
  simpa only [exec_dummyAdversary] using heq (fun _ _ => p) e.secParam

/-- A Hoare triple for a caller program `prog` run against the machine `m` from state `s₀` under
the import prefix `b`: every reply of `m` fits in `L` bits, for every import oracle, and every
supported result and final state satisfy `post`. -/
@[expose] def RepliesFitPost {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (m : Machine I E) (iI : WordInterface I) (iE : WordInterface E) (b L : ℕ)
    (prog : ProbOracleComp E α) (s₀ : m.State) (post : α → m.State → Prop) : Prop :=
  (∀ (State : Type) (oracle : iI.Channel × List Bool → StateT State PMF (List Bool)) (s : State),
      RepliesFitOn m iI iE b L oracle prog s₀ s) ∧
    ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s₀)), post y.1 y.2

namespace RepliesFitPost

variable {ιI ιE α β : Type} {I : ιI → Type} {E : ιE → Type} {m : Machine I E}
  {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}

/-- Returning a value makes no calls and keeps the state. -/
theorem pure {a : α} {s₀ : m.State} {post : α → m.State → Prop} (h : post a s₀) :
    RepliesFitPost m iI iE b L (Pure.pure a) s₀ post :=
  ⟨fun _ _ s => .pure a s₀ s, fun y hy => by
    rw [Machine.runFrom_pure] at hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    exact h⟩

/-- One call: its reply fits, and the reply and next state satisfy the postcondition. -/
theorem query {q : ιE} {s₀ : m.State} {post : E q → m.State → Prop}
    (h : ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s₀)),
      (iE.reply q y.1).length ≤ L ∧ post y.1 y.2) :
    RepliesFitPost m iI iE b L (ProbOracleComp.query q) s₀ post :=
  ⟨fun _ oracle _ => .query (fun x hx => (h x.1 (ProbOracleComp.mem_support_of_mem oracle hx)).1)
    fun x _ => .pure x.1.1 x.1.2 x.2, fun y hy => (h y (by rwa [Machine.runFrom_query] at hy)).2⟩

/-- Sequencing: the continuation is checked from every outcome allowed by the first program. -/
theorem bind {prog : ProbOracleComp E α} {k : α → ProbOracleComp E β} {s₀ : m.State}
    {mid : α → m.State → Prop} {post : β → m.State → Prop}
    (hprog : RepliesFitPost m iI iE b L prog s₀ mid)
    (hk : ∀ a s, mid a s → RepliesFitPost m iI iE b L (k a) s post) :
    RepliesFitPost m iI iE b L (prog >>= k) s₀ post := by
  refine ⟨fun State oracle s => (hprog.1 State oracle s).bind fun a s₁ s' hy =>
    (hk _ _ (hprog.2 (a, s₁) (ProbOracleComp.mem_support_of_mem oracle hy))).1 State oracle s',
    fun y hy => ?_⟩
  rw [Machine.runFrom_bind] at hy
  obtain ⟨x, hx, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  exact (hk _ _ (hprog.2 x hx)).2 y hy

/-- Sampling: the continuation is checked from every value in the support of `p`. -/
theorem sample_bind {p : ProbComp α} {k : α → ProbOracleComp E β} {s₀ : m.State}
    {post : β → m.State → Prop}
    (h : ∀ a ∈ p.eval.support, RepliesFitPost m iI iE b L (k a) s₀ post) :
    RepliesFitPost m iI iE b L (ProbOracleComp.sample p >>= k) s₀ post := by
  refine ⟨fun State oracle s => RepliesFitOn.bind_sample_iff.mpr fun a ha =>
    (h a ha).1 State oracle s, fun y hy => ?_⟩
  rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left] at hy
  obtain ⟨a, ha, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at ha
  exact (h a ha).2 y hy

/-- Weakening the postcondition. -/
theorem mono {prog : ProbOracleComp E α} {s₀ : m.State} {post post' : α → m.State → Prop}
    (h : RepliesFitPost m iI iE b L prog s₀ post) (hpost : ∀ a s, post a s → post' a s) :
    RepliesFitPost m iI iE b L prog s₀ post' :=
  ⟨h.1, fun y hy => hpost _ _ (h.2 y hy)⟩

/-- Postprocessing the result of a program. -/
theorem map {prog : ProbOracleComp E α} {f : α → β} {s₀ : m.State}
    {post : β → m.State → Prop}
    (h : RepliesFitPost m iI iE b L prog s₀ fun a s => post (f a) s) :
    RepliesFitPost m iI iE b L (f <$> prog) s₀ post := by
  rw [← bind_pure_comp]
  exact h.bind fun _ _ => .pure

/-- Running a finite family of state-preserving programs with `OracleComp.pi` fits and preserves
the state whenever each component does. -/
theorem pi_const {s₀ : m.State} :
    ∀ {k : ℕ} {α : Fin k → Type} {progs : ∀ i, ProbOracleComp E (α i)} {val : ∀ i, α i},
      (∀ i, RepliesFitPost m iI iE b L (progs i) s₀ fun a s => a = val i ∧ s = s₀) →
      RepliesFitPost m iI iE b L (OracleComp.pi progs) s₀ fun f s => f = val ∧ s = s₀
  | 0, _, _, _, _ => .pure ⟨funext fun i => i.elim0, rfl⟩
  | _ + 1, _, _, _, h =>
    (h 0).bind fun _ s₁ ⟨ha, hs⟩ => by
      subst hs
      exact RepliesFitPost.map <|
        (pi_const fun i => h i.succ).mono fun _ _ ⟨hf, hs'⟩ =>
          ⟨funext fun i => Fin.cases ha (fun j => congrFun hf j) i, hs'⟩

end RepliesFitPost

/-- Length bounds for every activation of the machine `m` under the import prefix `b`, given by a
state size measure `size` and one monotone function `rep`. A reply is bounded in terms of the
request length plus the current state size. The state grows by a function of the request length
alone. -/
structure ActivationBounds {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} (m : Machine I E)
    (iI : WordInterface I) (iE : WordInterface E) (b : ℕ) (size : m.State → ℕ) (rep : ℕ → ℕ) :
    Prop where
  /-- The bound function is monotone. -/
  mono : Monotone rep
  /-- Reply and state-growth bounds of one activation. -/
  step : ∀ q s, ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)),
    (iE.reply q y.1).length ≤ rep ((iE.request q).length + size s) ∧
      size y.2 ≤ size s + rep (iE.request q).length

/-- One call to a machine with `ActivationBounds`, for a request of length at most `z` and a state
of size at most `w`. -/
theorem ActivationBounds.query_fits {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L z w : ℕ}
    {size : m.State → ℕ} {rep : ℕ → ℕ} (h : ActivationBounds m iI iE b size rep) {q : ιE}
    {s₀ : m.State} (hz : (iE.request q).length ≤ z) (hw : size s₀ ≤ w) (hL : rep (z + w) ≤ L) :
    RepliesFitPost m iI iE b L (ProbOracleComp.query q) s₀ fun r s =>
      (iE.reply q r).length ≤ rep (z + w) ∧ size s ≤ w + rep z :=
  .query fun y hy =>
    have hy := h.step q s₀ y hy
    have hr := hy.1.trans (h.mono (Nat.add_le_add hz hw))
    ⟨hr.trans hL, hr, hy.2.trans (Nat.add_le_add hw (h.mono hz))⟩

/-- Reply caps for a composition `W.comp P` along a caller program of bounded request cost. The
invariant `inv k sW sP` relates the remaining cost `k` to both machine states. If every activation
of `W` keeps `inv` while the replies of `P` to `W` and of `W` to the caller fit in `L` bits, then
all replies of both kinds fit along the whole program. No request-cost bound for `W` itself is
needed. -/
theorem RepliesFitPost.runFrom_comp_of_inv {ιI ιJ ιE α : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} {W : Machine J E} {P : Machine I J} {iI : WordInterface I}
    {iJ : WordInterface J} {iE : WordInterface E} {b L : ℕ}
    (inv : ℕ → W.State → P.State → Prop)
    (step : ∀ k q sW sP, inv (k + iE.requestCost (.inr q)) sW sP →
      RepliesFitPost P iI iJ b L ((W.handle q).run sW) sP fun y s =>
        (iE.reply q y.1).length ≤ L ∧ inv k y.2 s)
    {prog : ProbOracleComp E α} {k : ℕ} (hk : OracleComp.IsCostBounded iE.requestCost prog k) :
    ∀ sW sP, inv k sW sP →
      RepliesFitPost P iI iJ b L (W.runFrom prog sW) sP (fun _ _ => True) ∧
        ∀ (State : Type) (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
          (s : State), RepliesFitOn (W.comp P) iI iE b L oracle prog (sW, sP) s := by
  induction hk with
  | pure a _ => exact fun sW sP _ => ⟨.pure trivial, fun _ _ s =>
    RepliesFitOn.pure (m := W.comp P) a (sW, sP) s⟩
  | liftBind op cont k _ ih =>
    intro sW sP hinv
    cases op with
    | inl j =>
      have hrun : W.runFrom (PFunctor.FreeM.liftBind (Sum.inl j) cont) sW =
          ProbOracleComp.sample (ProbComp.unifFin j) >>= fun a => W.runFrom (cont a) sW :=
        (Machine.runFrom_bind W (ProbOracleComp.sample (ProbComp.unifFin j)) cont sW).trans
          ((congrArg (· >>= _) (Machine.runFrom_sample W _ sW)).trans (bind_map_left _ _ _))
      exact ⟨(congrArg (fun p => RepliesFitPost P _ _ b L p sP _) hrun).mpr
        (.sample_bind fun a _ => (ih a sW sP hinv).1),
        fun State oracle s => .coin fun a => (ih a sW sP hinv).2 State oracle s⟩
    | inr q =>
      have hstep := step k q sW sP hinv
      have hrun : W.runFrom (PFunctor.FreeM.liftBind (Sum.inr q) cont) sW =
          (W.handle q).run sW >>= fun y => W.runFrom (cont y.1) y.2 :=
        (Machine.runFrom_bind W (ProbOracleComp.query q) cont sW).trans
          (congrArg (· >>= _) (Machine.runFrom_query W q sW))
      refine ⟨(congrArg (fun p => RepliesFitPost P _ _ b L p sP _) hrun).mpr
        (hstep.bind fun y s hy => (ih y.1 y.2 s hy.2).1), fun State oracle s => ?_⟩
      have hout : ∀ z ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI b
          (((W.comp P).handle q).run (sW, sP))) s).support,
          ∃ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
            (P.runFrom ((W.handle q).run sW) sP)), z.1 = (y.1.1, (y.1.2, y.2)) := fun z hz => by
        have hm := ProbOracleComp.mem_support_of_mem oracle hz
        change z.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
          (Equiv.prodAssoc _ _ _ <$> P.runFrom ((W.handle q).run sW) sP)) at hm
        rw [ProbOracleComp.lowerWith_map] at hm
        obtain ⟨y, hy, he⟩ := OracleComp.mem_supportWith_map_iff.mp hm
        exact ⟨y, hy, he.symm⟩
      refine .query (fun ⟨z, _⟩ hz => ?_) fun ⟨z, s'⟩ hz => ?_ <;>
        obtain ⟨y, hy, he⟩ := hout _ hz <;> cases he
      · exact (hstep.2 y hy).1
      · exact (ih y.1.1 y.1.2 y.2 (hstep.2 y hy).2).2 State oracle s'

section CompOfRepliesFitPost

open Cslib.Probability.ControlTime Turing.MultiTapeTM

/-- Strict PPT of a composition whose callee `D` has no oracle (`OracleSpec.empty`), when the caller
`A` may forward replies not bounded in terms of its request. It suffices that along every activation
of `A`, given a single-step bound `(L, G)` for callee calls of request length at most `u req.2` from
states of size at most `size sD + k * G`, all callee replies fit in `L` bits, the callee state grows
by at most `k * G`, and each reachable post-state of `A` is also reached when replies are truncated
to the constant length `b₀`. -/
theorem PPTCertificate.isPPT_comp_of_repliesFitPost {n : ℕ} {ιJ ιE : Type} {J : ιJ → Type}
    {E : ιE → Type} {A : ℕ → Finset (Fin n) → Machine J E}
    {D : ℕ → Finset (Fin n) → Machine OracleSpec.empty J}
    {iJ : WordInterface J} {iE : WordInterface E} (a : PPTCertificate A iJ iE)
    (d : PPTCertificate D WordInterface.empty iJ) (b₀ k : ℕ) {u : List Bool → ℕ}
    (hu : ComputableInPolyTime u encBits encUnary)
    (hfit : ∀ (p : PPTParam n) (req : iE.Channel × List Bool) sA sD L G
      (size : (D p.secParam p.corrupted).State → ℕ), b₀ ≤ L →
      (∀ q s, (iJ.request q).length ≤ u req.2 → size s ≤ size sD + k * G →
        ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((D p.secParam p.corrupted).handle q).run s)),
        (iJ.reply q y.1).length ≤ L ∧ size y.2 ≤ size s + G) →
      RepliesFitPost (D p.secParam p.corrupted) WordInterface.empty iJ p.replyBound L
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run sA) sD
        fun y s => (∃ r, (r, y.2) ∈ OracleComp.support (ProbOracleComp.lowerWith iJ b₀
          (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run sA))) ∧
            size s ≤ size sD + k * G) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) WordInterface.empty iE := by
  obtain ⟨cR, dR, cG, dG, -, -, -, -, hd⟩ := d.exists_empty_handle_bounds
  let K := 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iJ.Channel + 8
  let rep (κ x : ℕ) := gluePoly cR dR (4 * κ + K + 2 * x) + gluePoly cG dG (4 * κ + K + 2 * x)
  have hmono κ : Monotone (rep κ) := fun x y h => Nat.add_le_add
    (gluePoly_mono_right _ _ (by omega)) (gluePoly_mono_right _ _ (by omega))
  let cap (x : PPTParam n × (iE.Channel × List Bool) × List Bool) :=
    rep x.1.secParam (u x.2.1.2 + (((a.codec.comp d.codec x.1.secParam x.1.corrupted).enc
      ((a.codec.comp d.codec x.1.secParam x.1.corrupted).decode x.2.2)).length +
        k * rep x.1.secParam (u x.2.1.2))) + b₀
  have hfit (p : PPTParam n) (req : iE.Channel × List Bool) sA sD L
      (hL : rep p.secParam (u req.2 + (((d.codec p.secParam p.corrupted).enc sD).length +
        k * rep p.secParam (u req.2))) + b₀ ≤ L) :=
    hfit p req sA sD L (rep p.secParam (u req.2)) (fun s => ((d.codec _ _).enc s).length)
      ((Nat.le_add_left _ _).trans hL) fun q s hq hs y hy => by
      have h := hd p q s y hy
      refine ⟨((h.1.trans (gluePoly_mono_right _ _ ?_)).trans (Nat.le_add_right _ _)).trans
        (((hmono p.secParam (Nat.add_le_add hq hs)).trans (Nat.le_add_right _ _)).trans hL),
        h.2.trans (Nat.add_le_add_left (((gluePoly_mono_right _ _ ?_).trans
          (Nat.le_add_left _ _)).trans (hmono p.secParam hq)) _)⟩ <;> dsimp only [K] <;> omega
  have hrep : ComputableInPolyTime (fun x : PPTParam n × List Bool => rep x.1.secParam (u x.2))
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt [rep, gluePoly]
  refine ⟨.compOfReachable a d cap ?_ (fun x σ o τ => ?_)
    (fun p w => 2 * a.growth ⟨p.secParam, b₀, p.corrupted⟩ w + k * rep p.secParam (u w)) ?_
    fun p req st r hr => ?_⟩
  · have h1 : ComputableInPolyTime (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        (x.1, x.2.2)) (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
        (encProd (encPPTParam n) encBits) := by realize_ppt [encHandlerCall]
    have h2 := ComputableInPolyTime.length_bits.comp ((WordCodec.normalize_prod
      (fun p : PPTParam n => a.codec p.secParam p.corrupted)
      (fun p : PPTParam n => d.codec p.secParam p.corrupted) a.normalize d.normalize).comp h1)
    have h3 : ComputableInPolyTime (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        (x.1.secParam, u x.2.1.2)) (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
        (encProd encUnary encUnary) := by realize_ppt [encHandlerCall]
    realize_ppt [cap, rep, gluePoly]
  · refine (hfit x.1 x.2.1 _ _ (cap x) (Nat.add_le_add_right (hmono _ (Nat.add_le_add_left
      (Nat.add_le_add_right ?_ _) _)) _)).1 σ o τ
    change ((d.codec x.1.secParam x.1.corrupted).enc ((d.codec x.1.secParam x.1.corrupted).decode
      (dropDelimited x.2.2))).length ≤ (encProd _ _ (_, _)).length
    enc_len
  · have hcut : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
        ((⟨x.1.secParam, b₀, x.1.corrupted⟩ : PPTParam n), x.2))
        (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
    exact ((PolyBounded.const 2).mul (a.growth_poly.comp hcut.polyBounded_length)).add
      ((PolyBounded.const k).mul hrep.polyBounded)
  · rw [wordHandle, OracleComp.mem_supportWith_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    have hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (Equiv.prodAssoc _ _ _ <$> (D _ _).runFrom
          (((A _ _).handle (iE.decodeQuery req.1 req.2)).run st.1) st.2)) :=
      (a.codec.comp d.codec p.secParam p.corrupted).decode_enc st ▸ hy
    rw [ProbOracleComp.lowerWith_map] at hy'
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
    obtain ⟨⟨r, hr⟩, hs⟩ := (hfit p req st.1 st.2 _ le_rfl).2 v hv
    have ha := a.preserve ⟨p.secParam, b₀, p.corrupted⟩ req st.1 _ (by
      rw [wordHandle, WordCodec.decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨_, hr, rfl⟩)
    change (encProd (a.codec _ _).enc (d.codec _ _).enc (v.1.2, v.2)).length ≤
      (encProd (a.codec _ _).enc (d.codec _ _).enc (st.1, st.2)).length + _
    dsimp only at ha
    enc_len

end CompOfRepliesFitPost

end Cslib.Crypto.Protocols.UC

end
