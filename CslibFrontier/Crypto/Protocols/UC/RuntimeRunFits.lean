/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Branch-Wise Reply-Fit Query Extraction for Finite-Control Runtime

Provides the generic branch-wise reply-length predicate `RunFits` and the runtime-to-query
extraction theorem `exec_eq_queryBounded_of_withinEnv` over `Computational.WithinEnvControlTime`
(#10521).

Unlike `Computational.exists_queryBounded_equiv_of_withinEnvControlTime` in
`CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete` (which requires a global state-invariant cap on
every reachable state of the oracle), `RunFits` tracks reply-length bounds along each reachable
execution branch of a `ProbOracleComp`, enabling `Machine.comp` composition of `RepliesFitOn`
certificates into `exec_eq_queryBounded_of_withinEnv`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RunFits`: branch-wise reply-length fit predicate on a
  `ProbOracleComp` executed against a stateful oracle starting from state `s`.

## Main results

* `Cslib.Crypto.Protocols.UC.RunFits.runWith_lowerWith`: `RunFits` preserves the exact joint
  distribution when lowering via `ProbOracleComp.lowerWith` against `WordInterface.encodeOracle`.
* `Cslib.Crypto.Protocols.UC.RunFits.of_repliesFitOn_empty`: converts `RepliesFitOn` over
  `WordInterface.empty` into `RunFits` for `Machine.handle`.
* `Cslib.Crypto.Protocols.UC.RunFits.of_bind`, `Cslib.Crypto.Protocols.UC.RunFits.of_sample_bind`,
  `Cslib.Crypto.Protocols.UC.RunFits.of_comp_reachable`: monadic splitting and `Machine.comp`
  composition for `RunFits`.
* `Cslib.Crypto.Protocols.UC.exec_eq_queryBounded_of_withinEnv`: extracts a single query-bounded
  environment program from `Computational.WithinEnvControlTime` matching `(M_cl.run (Z κ z)).eval`
  for every closed machine satisfying `RunFits`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open _root_.Turing _root_.Turing.MultiTapeTM

/-- Branch-wise reply-length fit predicate on a `ProbOracleComp` executed against stateful oracle
`oracle` starting from state `s`. -/
inductive RunFits {ιE α σ : Type} {E : ιE → Type}
    (iE : WordInterface E) (oracle : (q : ιE) → StateT σ PMF (E q)) (L : ℕ) :
    ProbOracleComp E α → σ → Prop where
  | pure (a : α) (s : σ) : RunFits iE oracle L (.pure a) s
  | coin {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp E α} {s : σ}
      (next : ∀ a, RunFits iE oracle L (cont a) s) :
      RunFits iE oracle L (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont) s
  | query {q : ιE} {cont : E q → ProbOracleComp E α} {s : σ}
      (fits : ∀ x ∈ (oracle q s).support, (iE.reply q x.1).length ≤ L)
      (next : ∀ x ∈ (oracle q s).support, RunFits iE oracle L (cont x.1) x.2) :
      RunFits iE oracle L (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont) s

/-- Under `RunFits iE oracle L prog s`, lowering `prog` via `lowerWith iE L` against
`iE.encodeOracle oracle` preserves the exact joint distribution of `runWith oracle prog s`. -/
theorem RunFits.runWith_lowerWith {ιE α σ : Type} {E : ιE → Type}
    {iE : WordInterface E} {oracle : (q : ιE) → StateT σ PMF (E q)} {L : ℕ}
    {prog : ProbOracleComp E α} {s : σ} (h : RunFits iE oracle L prog s) :
    ProbOracleComp.runWith (iE.encodeOracle oracle) (prog.lowerWith iE L) s =
      ProbOracleComp.runWith oracle prog s := by
  induction h with
  | pure a s => uc_norm [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  | @coin k cont s _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    uc_norm [hk, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
    exact congrArg (PMF.bind _) (funext fun a => ih a)
  | @query q cont s fits _ ih =>
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    have hstep : ProbOracleComp.runWith (iE.encodeOracle oracle) (iE.lowerQuery L q) s =
        oracle q s := by
      rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, iE.encodeOracle_apply]
      generalize hqd : iE.decodeQuery (iE.channel q) (iE.request q) = q'
      rw [iE.decodeQuery_request] at hqd
      subst hqd
      simp only [_root_.PMF.map_comp, Function.comp_def]
      exact (PMF.map_congr_on_support (oracle q s) _ id fun x hx => by
        dsimp only [Prod.map_apply, id_eq]
        rw [List.take_of_length_le (fits x hx), iE.decodeReply_reply]).trans
        (_root_.PMF.map_id _)
    uc_norm [hq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      hstep]
    exact PMF.bind_congr_on_support _ _ _ fun x hx => ih x hx

/-- Convert `RepliesFitOn` over `WordInterface.empty` into `RunFits` for `Machine.handle`. -/
theorem RunFits.of_repliesFitOn_empty {ιE α σ : Type} {E : ιE → Type}
    {M : Machine OracleSpec.empty E} {iE : WordInterface E} {b L : ℕ}
    {oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)}
    {prog : ProbOracleComp E α} {s₀ : M.State} {s : σ}
    (h : RepliesFitOn M WordInterface.empty iE b L oracle prog s₀ s) :
    RunFits iE (fun q st => Machine.closeEval ((M.handle q).run st)) L prog s₀ := by
  induction h with
  | pure a s0 _ => exact .pure a s0
  | coin _ ih => exact .coin ih
  | @query q cont s0 s fits _ ih =>
    have hm : ∀ x ∈ (Machine.closeEval ((M.handle q).run s0)).support,
        (x, s) ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith WordInterface.empty b ((M.handle q).run s0)) s).support :=
      fun x hx => by
        rw [runWith_lowerWith_empty, _root_.PMF.mem_support_map_iff]
        exact ⟨x, hx, rfl⟩
    exact .query (fun x hx => fits (x, s) (hm x hx)) fun x hx => ih (x, s) (hm x hx)

/-- Split `RunFits` across a monadic bind `p >>= k`. -/
theorem RunFits.of_bind {ιE α β σ : Type} {E : ιE → Type}
    {iE : WordInterface E} {o : (q : ιE) → StateT σ PMF (E q)} {L : ℕ}
    {p : ProbOracleComp E α} {k : α → ProbOracleComp E β} {s : σ}
    (h : RunFits iE o L (p >>= k) s) :
    RunFits iE o L p s ∧
      ∀ a s', (a, s') ∈ (ProbOracleComp.runWith o p s).support → RunFits iE o L (k a) s' := by
  induction p generalizing s with
  | pure a =>
    refine ⟨.pure a s, fun a' s' hx => ?_⟩
    rw [show (PFunctor.FreeM.pure a : ProbOracleComp E α) = _root_.Pure.pure a from rfl,
      ProbOracleComp.runWith_pure, _root_.PMF.mem_support_pure_iff] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact h
  | liftBind op cont ih =>
    cases op with
    | inl m =>
      have hk : PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE) cont >>= k =
          PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE) (fun u => cont u >>= k) := rfl
      rw [hk] at h
      cases h with | coin next =>
      have hs : PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE) cont =
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) := rfl
      refine ⟨.coin fun u => (ih u (next u)).1, fun a' s' hx => ?_⟩
      uc_norm [hs, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample] at hx
      rw [_root_.PMF.mem_support_bind_iff] at hx
      obtain ⟨u, _, hu⟩ := hx
      exact (ih u (next u)).2 a' s' hu
    | inr q =>
      have hk : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont >>= k =
          PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) (fun r => cont r >>= k) := rfl
      rw [hk] at h
      cases h with | query fits next =>
      have hs : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
          (ProbOracleComp.query q >>= cont) := rfl
      refine ⟨.query fits fun x hx => (ih x.1 (next x hx)).1, fun a' s' hx => ?_⟩
      uc_norm [hs, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx
      rw [_root_.PMF.mem_support_bind_iff] at hx
      obtain ⟨⟨r, st⟩, hr, hcont⟩ := hx
      exact (ih r (next (r, st) hr)).2 a' s' hcont

/-- Extract branch-wise `RunFits` of the continuation `k a` for every sampled outcome
`a ∈ p.eval.support`. -/
theorem RunFits.of_sample_bind {ιE α β σ : Type} {E : ιE → Type}
    {iE : WordInterface E} {o : (q : ιE) → StateT σ PMF (E q)} {L : ℕ}
    {p : ProbComp α} {k : α → ProbOracleComp E β} {s : σ}
    (h : RunFits iE o L (ProbOracleComp.sample p >>= k) s) :
    ∀ a ∈ p.eval.support, RunFits iE o L (k a) s := by
  induction p generalizing s with
  | pure a =>
    intro a' ha'
    rw [show (PFunctor.FreeM.pure a : ProbComp α) = _root_.Pure.pure a from rfl,
      ProbComp.eval_pure, _root_.PMF.mem_support_pure_iff] at ha'
    subst ha'
    rw [show (PFunctor.FreeM.pure a' : ProbComp α) = _root_.Pure.pure a' from rfl,
      ProbOracleComp.sample_pure, pure_bind] at h
    exact h
  | liftBind m cont ih =>
    have hs : ProbOracleComp.sample (spec := E) (PFunctor.FreeM.liftBind m cont) =
        PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE)
          (fun u => ProbOracleComp.sample (spec := E) (cont u)) := by
      have hq : PFunctor.FreeM.liftBind m cont = ((OracleComp.query m : ProbComp _) >>= cont) := rfl
      rw [hq, ProbOracleComp.sample_bind]
      rfl
    have hbind : PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE)
          (fun u => ProbOracleComp.sample (spec := E) (cont u)) >>= k =
        PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ιE)
          (fun u => ProbOracleComp.sample (spec := E) (cont u) >>= k) := rfl
    rw [hs, hbind] at h
    cases h with | coin next =>
    intro a' ha'
    have hq : PFunctor.FreeM.liftBind m cont = ((OracleComp.query m : ProbComp _) >>= cont) := rfl
    rw [hq, ProbComp.eval_bind, _root_.PMF.mem_support_bind_iff] at ha'
    obtain ⟨u, _, hu⟩ := ha'
    exact ih u (next u) a' hu

/-- Compose outer `RepliesFitOn` on `M₁` with inner `RunFits` on `M₂` into `RunFits` for
`M₁.comp M₂`. -/
theorem RunFits.of_comp_reachable {ι₁ ι₂ α : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    {M₁ : Machine E₂ E₁} {M₂ : Machine OracleSpec.empty E₂}
    {i₁ : WordInterface E₁} {i₂ : WordInterface E₂}
    {L₂ L₁ : ℕ} {prog : ProbOracleComp E₁ α} {s₁ : M₁.State} {s₂ : M₂.State}
    (h₁ : RepliesFitOn M₁ i₂ i₁ L₂ L₁
      (i₂.encodeOracle fun q st => Machine.closeEval ((M₂.handle q).run st)) prog s₁ s₂)
    (h₂ : RunFits i₂ (fun q st => Machine.closeEval ((M₂.handle q).run st)) L₂
      (M₁.runFrom prog s₁) s₂) :
    RunFits i₁ (fun q st => Machine.closeEval (((M₁.comp M₂).handle q).run st)) L₁ prog
      (s₁, s₂) := by
  let o₂ q st := Machine.closeEval ((M₂.handle q).run st)
  induction prog generalizing s₁ s₂ with
  | pure a => exact .pure a (s₁, s₂)
  | liftBind op cont ih =>
    cases op with
    | inl m =>
      cases h₁ with | coin next₁ =>
      have hrf : M₁.runFrom (PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ι₁) cont) s₁ =
          PFunctor.FreeM.liftBind (Sum.inl m : ℕ ⊕ ι₂) (fun u => M₁.runFrom (cont u) s₁) := rfl
      rw [hrf] at h₂
      cases h₂ with | coin next₂ =>
      exact .coin fun a => ih a (next₁ a) (next₂ a)
    | inr q =>
      cases h₁ with | query fits₁ next₁ =>
      have hrf : M₁.runFrom (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ι₁) cont) s₁ =
          ((M₁.handle q).run s₁ >>= fun res => M₁.runFrom (cont res.1) res.2) := by
        change M₁.runFrom (ProbOracleComp.query q >>= cont) s₁ = _
        uc_norm [Machine.runFrom_bind, Machine.runFrom_query]
      rw [hrf] at h₂
      obtain ⟨hfit_p, hcont_p⟩ := RunFits.of_bind h₂
      have hlow : ProbOracleComp.runWith (i₂.encodeOracle o₂)
            (ProbOracleComp.lowerWith i₂ L₂ ((M₁.handle q).run s₁)) s₂ =
          ProbOracleComp.runWith o₂ ((M₁.handle q).run s₁) s₂ := hfit_p.runWith_lowerWith
      have hcomp : Machine.closeEval (((M₁.comp M₂).handle q).run (s₁, s₂)) =
          (ProbOracleComp.runWith o₂ ((M₁.handle q).run s₁) s₂).map (Equiv.prodAssoc _ _ _) := by
        rw [Machine.closeEval_comp_handle, Machine.closeEval_runFrom]
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨⟨⟨r, s₁'⟩, s₂'⟩, hy, hxy⟩ :=
          (_root_.PMF.mem_support_map_iff (Equiv.prodAssoc (E₁ q) M₁.State M₂.State) _ x).mp
            (hcomp ▸ hx)
        have hxy' : x = (r, (s₁', s₂')) := hxy.symm
        subst hxy'
        exact fits₁ ((r, s₁'), s₂') (hlow ▸ hy)
      · obtain ⟨⟨⟨r, s₁'⟩, s₂'⟩, hy, hxy⟩ :=
          (_root_.PMF.mem_support_map_iff (Equiv.prodAssoc (E₁ q) M₁.State M₂.State) _ x).mp
            (hcomp ▸ hx)
        have hxy' : x = (r, (s₁', s₂')) := hxy.symm
        subst hxy'
        exact ih r (next₁ ((r, s₁'), s₂') (hlow ▸ hy)) (hcont_p (r, s₁') s₂' hy)

/-- Under `Computational.WithinEnvControlTime`, extract a single query-bounded program `Zq`
reproducing the exact evaluation distribution of `(M_cl.run (Z κ z)).eval` for every closed machine
`M_cl` whose execution replies satisfy `RunFits`. -/
theorem exec_eq_queryBounded_of_withinEnv {n : ℕ} {I O NQ NR : Type}
    {party : WordPort (Fin n × I) (Option O)} {net : WordPort NQ NR}
    {κ rcMax auxLen rc : ℕ} {b : StageControlBudget}
    {Z : Environment n I O NQ NR}
    (hEnv : Computational.WithinEnvControlTime party net κ rcMax auxLen b Z)
    (hrc : rc ≤ rcMax) {z : List Bool} (hz : z.length ≤ auxLen) :
    ∃ Zq : ProbOracleComp (execSpec n I O NQ NR) Bool,
      OracleComp.IsQueryBounded Zq (2 * b.steps) ∧
      ∀ M_cl : Machine OracleSpec.empty (execSpec n I O NQ NR),
        (∀ s ∈ M_cl.init.eval.support,
          RunFits (WordInterface.exec party net)
            (fun q st => Machine.closeEval ((M_cl.handle q).run st)) rc (Z κ z) s) →
        (M_cl.run (Z κ z)).eval = (M_cl.run Zq).eval := by
  obtain ⟨T, k, Control, _, M, _, _, hTle, hM⟩ := hEnv
  let iface := WordInterface.exec party net
  let lift (cw : iface.Channel × List Bool) : ProbOracleComp (execSpec n I O NQ NR) (List Bool) :=
    iface.reply (iface.decodeQuery cw.1 cw.2) <$> ProbOracleComp.query (iface.decodeQuery cw.1 cw.2)
  let Zq : ProbOracleComp (execSpec n I O NQ NR) Bool := Decoder.bool.decode <$>
    ProbOracleComp.simulate lift (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))
  refine ⟨Zq, (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isQueryBounded_simulate_withSamples
        (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
        (Turing.MultiTapePTM.isQueryBounded_ptm_runFrom M _ _)),
    fun M_cl hfits => ?_⟩
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  let o_cl q st := Machine.closeEval ((M_cl.handle q).run st)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  obtain ⟨hlaw, hhalt⟩ := hM ⟨κ, rc, z⟩ _ (iface.encodeOracle o_cl) s
  have hpad := Turing.MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted M
    (iface.encodeOracle o_cl) (M.initialConfig _) (hTle rc hrc z hz) s hhalt
  have hdec : (_root_.PMF.map (Decoder.bool.decode ∘ Prod.fst)
      (ProbOracleComp.runWith (iface.encodeOracle o_cl)
        (encBool <$> ProbOracleComp.lowerWith iface rc (Z κ z)) s)) =
      _root_.PMF.map Prod.fst (ProbOracleComp.runWith o_cl (Z κ z) s) := by
    uc_norm [ProbOracleComp.runWith_map, Decoder.decode_enc]
    rw [(hfits s hs).runWith_lowerWith]
  have hsim : _root_.PMF.map Prod.fst (ProbOracleComp.runWith o_cl Zq s) =
      _root_.PMF.map (Decoder.bool.decode ∘ Prod.fst)
        (ProbOracleComp.runWith (iface.encodeOracle o_cl)
          (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s) := by
    uc_norm [Zq, ProbOracleComp.runWith_map, runWith_norm]
    refine congrArg (_root_.PMF.map _) (congrArg (fun f => ProbOracleComp.runWith f _ s) ?_)
    exact funext fun ⟨ch, w⟩ => funext fun t => (iface.encodeOracle_apply o_cl ch w t).symm
  change _root_.PMF.map Prod.fst (ProbOracleComp.runWith o_cl (Z κ z) s) =
    _root_.PMF.map Prod.fst (ProbOracleComp.runWith o_cl Zq s)
  rw [← hdec, hlaw, Turing.MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, ← hpad,
    ← ProbOracleComp.runWith_map, ← Turing.MultiTapePTM.runOracle_eq_map, ← hsim]

end Cslib.Crypto.Protocols.UC
