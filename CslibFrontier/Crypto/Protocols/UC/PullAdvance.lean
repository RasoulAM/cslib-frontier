/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Single-Activation Stepping and `runFrom` Unfoldings for Pull-to-Push Bridges

Extracts the single-activation stepping normal form (`CompStep`, `advance`) together with generic
`runFrom` and `closeProgram` execution unfoldings used by the typed push bridge
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`) after retirement of the legacy
untyped `UC.Push` runtime, keeping these helpers in a low-fan-out leaf module
instead of appending to `CslibFrontier/Crypto/Protocols/UC/Execution.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.CompStep`, `Cslib.Crypto.Protocols.UC.advance`: single-activation
  stepping normal form of a `ProbOracleComp` (with `rfl` unfoldings `advance_pure`,
  `advance_sample`, `advance_query`).

## Main results

* `Cslib.Crypto.Protocols.UC.advance_sample_bind`: unfolding `advance` across
  `ProbOracleComp.sample` followed by a continuation.
* `Cslib.Crypto.Protocols.UC.machine_runFrom_sample`: unfolding `M.runFrom` across an internal
  coin flip for any `Machine I E`.
* `Cslib.Crypto.Protocols.UC.liftRight_runFrom_sample`,
  `Cslib.Crypto.Protocols.UC.liftRight_runFrom_query`: unfolding `M.runFrom` over
  `Machine.liftRightProgram` for any `Machine I (L ⊕ₒ R)`.
* `Cslib.Crypto.Protocols.UC.liftAdversary_runFrom_inl`,
  `Cslib.Crypto.Protocols.UC.liftAdversary_runFrom_inr`,
  `Cslib.Crypto.Protocols.UC.liftAdversary_runFrom_congr`: unfolding `(liftAdversary M).runFrom`
  across environment party and adversary queries, and handler congruence under a unit-growth state
  potential.
* `Cslib.Crypto.Protocols.UC.execMachine_runFrom_party`,
  `Cslib.Crypto.Protocols.UC.execMachine_runFrom_adv_split`: unfolding `execMachine.runFrom`
  across environment party and adversary queries.
* `Cslib.Crypto.Protocols.UC.eval_exec_eq_bind_closeProgram`: commute `execMachine` initialization
  so `(A κ C).init` precedes `(π κ C).init` and expose the closed `runFrom` execution core.
* `Cslib.Crypto.Protocols.UC.isCostBounded_advance`: `advance` preserves any
  `OracleComp.IsCostBounded` budget restricted to internal coin-sampling calls (`Sum.inl`).
* `Cslib.Crypto.Protocols.UC.mem_support_advance_wait_isCostBounded`: any `CompStep.wait q cont`
  in `(advance prog).eval`'s support pays `cost (.inr q) ≤ n` and leaves every reply branch
  `cont r` with budget `n - cost (.inr q)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- One-step activation normal form of a `ProbOracleComp` after discharging internal coin flips:
either it returns a value (`done`) or pauses on its next external oracle query (`wait`). -/
inductive CompStep {ι : Type} (spec : ι → Type) (α : Type) : Type
  /-- Computation terminated with return value `a`. -/
  | done (a : α)
  /-- Computation suspended on external query `q` with continuation `cont`. -/
  | wait (q : ι) (cont : spec q → ProbOracleComp spec α)

/-- Advance a `ProbOracleComp` through all internal coin flips until it either returns (`done`) or
reaches its next external oracle query (`wait`). -/
@[expose] def advance {ι : Type} {spec : ι → Type} {α : Type} :
    ProbOracleComp spec α → ProbComp (CompStep spec α)
  | .pure a => pure (.done a)
  | .liftBind (.inl k) cont => do
    let a ← ProbComp.unifFin k
    advance (cont a)
  | .liftBind (.inr q) cont => pure (.wait q cont)

/-- Advancing a pure computation finishes immediately with `CompStep.done`. -/
@[simp] theorem advance_pure {ι : Type} {spec : ι → Type} {α : Type} (a : α) :
    advance (spec := spec) (pure a) = pure (.done a) := rfl

/-- Advancing a coin-flip query samples uniformly and continues recursively. -/
theorem advance_sample {ι : Type} {spec : ι → Type} {α : Type} (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp spec α) :
    advance (PFunctor.FreeM.bind (OracleComp.query (spec := probOracleSpec spec) (Sum.inl k))
        cont) =
      (ProbComp.unifFin k >>= fun a => advance (cont a)) := rfl

/-- Advancing an external oracle query pauses immediately with `CompStep.wait`. -/
theorem advance_query {ι : Type} {spec : ι → Type} {α : Type} (q : ι)
    (cont : spec q → ProbOracleComp spec α) :
    advance (PFunctor.FreeM.bind (OracleComp.query (spec := probOracleSpec spec) (Sum.inr q))
        cont) =
      pure (.wait q cont) := rfl

/-- Advancing a private `ProbComp` sample followed by `f` samples `m` and then advances `f`. -/
theorem advance_sample_bind {ι α β : Type} {spec : ι → Type} (m : ProbComp α)
    (f : α → ProbOracleComp spec β) :
    advance (ProbOracleComp.sample m >>= f) = m >>= fun a => advance (f a) := by
  induction m using OracleComp.induction with
  | pure a => simp only [ProbOracleComp.sample_pure, pure_bind]
  | query_bind k cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind, bind_assoc]
    change advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k))
      (fun a => ProbOracleComp.sample (cont a) >>= f)) = _
    rw [advance_sample, bind_assoc]
    simp only [ih]
    rfl

/-- Unfolding `Machine.runFrom` across an internal coin flip for any machine `M`. -/
theorem machine_runFrom_sample {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) {α : Type} (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp E α)
    (s : M.State) :
    M.runFrom (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) s =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => M.runFrom (cont a) s := by
  rw [PFunctor.FreeM.bind_eq_bind, ← ProbOracleComp.sample_unifFin, Machine.runFrom_sample_bind]

/-- Unfolding `Machine.runFrom` over `Machine.liftRightProgram` across an internal coin flip. -/
theorem liftRight_runFrom_sample {ιI ιL ιR : Type} {I : ιI → Type} (L : ιL → Type)
    {R : ιR → Type} (M : Machine I (L ⊕ₒ R)) {α : Type} (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp R α) (s : M.State) :
    M.runFrom (Machine.liftRightProgram L
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont)) s =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
        M.runFrom (Machine.liftRightProgram L (cont a)) s := by
  rw [PFunctor.FreeM.bind_eq_bind, ← ProbOracleComp.sample_unifFin,
    Machine.runFrom_liftRightProgram_sample_bind]

/-- Unfolding `Machine.runFrom` over `Machine.liftRightProgram` across a right-port query. -/
theorem liftRight_runFrom_query {ιI ιL ιR : Type} {I : ιI → Type} (L : ιL → Type)
    {R : ιR → Type} (M : Machine I (L ⊕ₒ R)) {α : Type} (q : ιR)
    (cont : R q → ProbOracleComp R α) (s : M.State) :
    M.runFrom (Machine.liftRightProgram L
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)) s =
      (M.handle (Sum.inr q)).run s >>= fun y =>
        M.runFrom (Machine.liftRightProgram L (cont y.1)) y.2 := by
  rw [PFunctor.FreeM.bind_eq_bind]
  change M.runFrom (Machine.liftRightProgram L (ProbOracleComp.query q >>= cont)) s = _
  uc_norm

section ExecUnfoldings

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}

/-- Unfolding `(liftAdversary M).runFrom` across an environment party query. -/
theorem liftAdversary_runFrom_inl {α : Type}
    (M : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR)) (p : Fin n × In)
    (cont : Option Out → ProbOracleComp (execSpec n In Out AdvQ AdvR) α) (s : M.State) :
    (liftAdversary (Out := Out) M).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (.inl p))) cont) s =
      ProbOracleComp.query (Sum.inl p) >>= fun r =>
        (liftAdversary (Out := Out) M).runFrom (cont r) s := by
  let LA := liftAdversary (n := n) (In := In) (Out := Out) M
  let sL : LA.State := s
  have hL : (LA.handle (.inl p)).run sL =
      (fun a => (a, sL)) <$> ProbOracleComp.query (Sum.inl p) := liftAdversary_handle_inl M p s
  exact (Machine.runFrom_bind LA (ProbOracleComp.query (.inl p)) cont sL).trans
    (by rw [Machine.runFrom_query, hL, bind_map_left])

/-- Unfolding `(liftAdversary M).runFrom` across an environment adversary query. -/
theorem liftAdversary_runFrom_inr {α : Type}
    (M : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR)) (q : AdvQ)
    (cont : AdvR → ProbOracleComp (execSpec n In Out AdvQ AdvR) α) (s : M.State) :
    (liftAdversary (Out := Out) M).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (.inr q))) cont) s =
      Machine.liftRightProgram (partySpec n In Out) ((M.handle q).run s) >>= fun y =>
        (liftAdversary (Out := Out) M).runFrom (cont y.1) y.2 := by
  let LA := liftAdversary (n := n) (In := In) (Out := Out) M
  let sL : LA.State := s
  exact (Machine.runFrom_bind LA (ProbOracleComp.query (.inr q)) cont sL).trans
    (congrArg (· >>= _) (Machine.runFrom_query LA (.inr q) sL))

/-- Congruence for `(liftAdversary M).runFrom` when a replacement handler `h` agrees with `M.handle`
on states of potential at most `B`, each activation of `M` raises `pot` by at most `1`, and `prog`
makes at most `k` external queries with `pot s + k ≤ B`. -/
theorem liftAdversary_runFrom_congr {α : Type}
    (M : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR))
    (h : (q : AdvQ) → StateT M.State (ProbOracleComp (netSpec NetQ NetR)) (netSpec AdvQ AdvR q))
    (pot : M.State → ℕ) (B : ℕ)
    (hagree : ∀ q s, pot s ≤ B → (h q).run s = (M.handle q).run s)
    (hgrow : ∀ q s, ∀ y ∈ OracleComp.support ((M.handle q).run s), pot y.2 ≤ pot s + 1)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α) {k : ℕ}
    (hprog : ProbOracleComp.IsQueryBounded prog k) (s : M.State) (hs : pot s + k ≤ B) :
    (liftAdversary (n := n) (In := In) (Out := Out) { M with handle := h }).runFrom prog s =
      (liftAdversary (n := n) (In := In) (Out := Out) M).runFrom prog s := by
  let M' : Machine (netSpec NetQ NetR) (netSpec AdvQ AdvR) := { M with handle := h }
  induction prog using OracleComp.induction generalizing k s with
  | pure a => rfl
  | query_bind u cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
    rcases u with m | (p | q)
    · refine (machine_runFrom_sample (liftAdversary M') m cont s).trans
        (Eq.trans ?_ (machine_runFrom_sample (liftAdversary M) m cont s).symm)
      exact bind_congr fun a => ih a (hcont a) s hs
    · simp only [Sum.elim_inr] at hle hcont
      refine (liftAdversary_runFrom_inl M' p cont s).trans
        (Eq.trans ?_ (liftAdversary_runFrom_inl M p cont s).symm)
      exact bind_congr fun a => ih a (hcont a) s (by omega)
    · simp only [Sum.elim_inr] at hle hcont
      refine (liftAdversary_runFrom_inr M' q cont s).trans
        (Eq.trans ?_ (liftAdversary_runFrom_inr M q cont s).symm)
      rw [show (M'.handle q).run s = (M.handle q).run s from hagree q s (by omega)]
      refine OracleComp.bind_congr_on_support fun y hy => ih y.1 (hcont y.1) y.2 ?_
      simp only [Machine.liftRightProgram, OracleComp.support,
        OracleComp.supportWith_interpret] at hy
      have := hgrow q s y (OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _) _ hy)
      omega

/-- Unfolding `execMachine.runFrom` across an environment party query. -/
theorem execMachine_runFrom_party (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    {α : Type} (i : Fin n) (x : In)
    (cont : Option Out → ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (sA : (A κ C).State) (sP : (π κ C).State) :
    (execMachine π A κ C).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl (i, x)))) cont) (sA, sP) =
      ((corruptRouter C (π κ C)).handle (Sum.inl (i, x))).run sP >>= fun y =>
        (execMachine π A κ C).runFrom (cont y.1) (sA, y.2) := by
  rw [PFunctor.FreeM.bind_eq_bind]
  erw [Machine.runFrom_bind,
    show OracleComp.query (spec := probOracleSpec (execSpec n In Out AdvQ AdvR))
      (Sum.inr (Sum.inl (i, x))) = ProbOracleComp.query (Sum.inl (i, x)) from rfl,
    Machine.runFrom_query]
  change ((Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C (π κ C)).runFrom
        ((Machine.liftRight (partySpec n In Out) (A κ C)).handle (Sum.inl (i, x)) sA) sP) >>=
      fun z => (execMachine π A κ C).runFrom (cont z.1) z.2) = _
  simp only [Machine.liftRight, StateT.lift, StateT.run, bind_pure_comp]
  erw [Machine.runFrom_map,
    show ProbOracleComp.query (Sum.inl (i, x)) =
      OracleComp.query (Sum.inr (Sum.inl (i, x))) from rfl,
    Machine.runFrom_query]
  simp only [bind_map_left]
  rfl

/-- Unfolding `execMachine.runFrom` across an environment adversary query. -/
theorem execMachine_runFrom_adv_split (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    {α : Type} (q : AdvQ)
    (cont : AdvR → ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (sA : (A κ C).State) (sP : (π κ C).State) :
    (execMachine π A κ C).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr q))) cont) (sA, sP) =
      (corruptRouter C (π κ C)).runFrom
          (liftNet (((A κ C).handle q).run sA)) sP >>=
        fun ((r, sA'), sP') => (execMachine π A κ C).runFrom (cont r) (sA', sP') := by
  rw [PFunctor.FreeM.bind_eq_bind]
  erw [Machine.runFrom_bind,
    show OracleComp.query (spec := probOracleSpec (execSpec n In Out AdvQ AdvR))
      (Sum.inr (Sum.inr q)) = ProbOracleComp.query (Sum.inr q) from rfl,
    Machine.runFrom_query]
  change ((Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C (π κ C)).runFrom
        (liftNet (((A κ C).handle q).run sA)) sP) >>=
      fun z => (execMachine π A κ C).runFrom (cont z.1) z.2) = _
  simp only [bind_map_left]
  rfl

/-- Commute `execMachine` initialization so `(A κ C).init` precedes `(π κ C).init` and expose
the closed `runFrom` execution core. -/
theorem eval_exec_eq_bind_closeProgram (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec π A C Z κ z).eval =
      ((A κ C).init.eval).bind fun sA =>
        ((π κ C).init.eval).bind fun sP =>
          (Prod.fst <$> Machine.closeProgram
            ((execMachine π A κ C).runFrom (Z κ z) (sA, sP))).eval := by
  have hinit : (execMachine π A κ C).init.eval =
      ((A κ C).init.eval).bind fun sA => ((π κ C).init.eval).map fun sP => (sA, sP) := by
    change (do let sP ← (π κ C).init; let sA ← (A κ C).init; return (sA, sP)).eval = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    rfl
  change (Machine.closeProgram (ProbOracleComp.sample (execMachine π A κ C).init >>= fun x =>
    Prod.fst <$> (execMachine π A κ C).runFrom (Z κ z) x)).eval = _
  uc_norm [hinit]

end ExecUnfoldings

section AdvanceProperties

/-- `advance` preserves any `OracleComp.IsCostBounded` budget when restricted to internal
coin-sampling queries (`Sum.inl`). For `cost := fun _ => 1`, this gives
`OracleComp.IsQueryBounded (advance prog) n` directly. -/
theorem isCostBounded_advance {ι : Type} {spec : ι → Type} {α : Type}
    {cost : ℕ ⊕ ι → ℕ} {prog : ProbOracleComp spec α} {n : ℕ}
    (h : OracleComp.IsCostBounded cost prog n) :
    OracleComp.IsCostBounded (fun k => cost (.inl k)) (advance prog) n := by
  induction prog using OracleComp.induction generalizing n with
  | pure a =>
    rw [advance_pure]
    exact OracleComp.IsCostBounded.pure (cost := fun k => cost (.inl k)) (CompStep.done a) n
  | query_bind q cont ih =>
    rcases OracleComp.IsCostBounded.liftBind_iff.mp h with ⟨hq, hcont⟩
    cases q with
    | inl k =>
      rw [advance_sample]
      exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hq, fun r => ih r (hcont r)⟩
    | inr q =>
      change OracleComp.IsCostBounded (fun j => cost (.inl j))
        (advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)) n
      rw [advance_query]
      exact OracleComp.IsCostBounded.pure (CompStep.wait q cont) n

/-- If `advance prog` can suspend at an external query `CompStep.wait q cont`, then `prog` pays
`cost (.inr q) ≤ n` and every reply branch `cont r` inherits residual budget
`n - cost (.inr q)`. -/
theorem mem_support_advance_wait_isCostBounded {ι : Type} {spec : ι → Type} {α : Type}
    {cost : ℕ ⊕ ι → ℕ} {prog : ProbOracleComp spec α} {n : ℕ}
    (hprog : OracleComp.IsCostBounded cost prog n)
    {q : ι} {cont : spec q → ProbOracleComp spec α}
    (hmem : CompStep.wait q cont ∈ (advance prog).eval.support) :
    cost (.inr q) ≤ n ∧ ∀ r, OracleComp.IsCostBounded cost (cont r) (n - cost (.inr q)) := by
  induction prog using OracleComp.induction generalizing n with
  | pure a =>
    rw [advance_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    cases hmem
  | query_bind u cont' ih =>
    rcases OracleComp.IsCostBounded.liftBind_iff.mp hprog with ⟨hu, hcont'⟩
    cases u with
    | inl k =>
      rw [advance_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨b, -, hb⟩
      rcases ih b (hcont' b) hb with ⟨hle, hcont⟩
      refine ⟨hle.trans (Nat.sub_le n (cost (.inl k))), fun r => ?_⟩
      exact (hcont r).mono (Nat.sub_le_sub_right (Nat.sub_le n (cost (.inl k))) _)
    | inr u =>
      rw [advance_query, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      cases hmem
      exact ⟨hu, hcont'⟩

end AdvanceProperties

end Cslib.Crypto.Protocols.UC
