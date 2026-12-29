/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Languages.Probabilistic.ZeroCoin
import CslibFrontier.Tactic.RealizePPT

/-!
# Runtime-aware concrete UC composition, asymptotic recovery, and sharpness

Connects the call-bounded concrete UC layer (`CslibFrontier.Crypto.Protocols.UC.ConcreteCalls` and
`CslibFrontier.Crypto.Protocols.UC.CompositionConcrete`) with the finite-control multi-tape PTM
runtime-budget layer (`CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete`):

1. **Execution-boundary runtime extraction (`ExecReplyBoundedOn`, `exec_eq_of_runEq`,
   `exists_ucWithinCalls_equiv_of_withinEnvControlTime`):** upgrades `RuntimeConcrete`'s
   `exists_queryBounded_equiv_of_withinEnvControlTime` from standalone runs to arbitrary
   `(π, A, C)` executions `exec π A C Z κ z` (including randomized initial states) whenever
   `execMachine π A κ C` preserves an encoded reply-length bound `≤ rc` at
   `WordInterface.exec party control`.
2. **Call-bounded to `RuntimeBudget` bridge & composition
   (`ConcreteWitness.of_ucWithinCalls_runtime`, `compSim_concreteWitness_runtime`,
   `compose_dummy_concreteWitness_runtime`, `compose_concreteWitness_runtime`,
   `compose_concreteEmulates_runtime`, `compose_emulatesOn_runtime`):** lifts call-bounded
   `ucWithinCalls` dummy emulation `(π, φ, S_D, ε)` with call budgets `(qρ, qA, qD)` and outer
   boundary reply caps `minCap₁` into `RuntimeBudget` `ConcreteWitness` / `ConcreteEmulates`
   bounds with composed runtime error
   `fun κ b => ε κ (ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ))` and simulator
   call budget `ucCompSimBound (qD κ + 1) (qA κ)`, plus asymptotic recovery to
   `UC.Computational.EmulatesOn`.
3. **Parameterized `< 1` runtime composition sharpness and instantiation witness
   (`emulatesOn_orRepeat_bernStep_diag`, `exists_compose_runtime_sharpness`,
   `exists_compose_runtime_factor_sharpness`, `exists_compose_runtime_threshold_sharpness`):**
   instantiates `compose_concreteWitness_runtime` and `compose_emulatesOn_runtime` on
   `UC.compose (orRepeatHybrid k) (bernStepProto L)` vs `falseStepProto`, realizes `askOnceEnv`
   concretely in `WithinRuntime` along a shared `RuntimeBudget.IsPolynomial` schedule for both
   subroutine and composed profiles, attains exact `< 1` advantage `1 - (1 - 1 / 2 ^ L) ^ k`,
   refutes tighter `c < k` concrete runtime bounds with non-tautological `< 1` subroutine bounds,
   and demonstrates genuine `0`-to-`1` threshold collapse for `thresholdProto k` whenever
   `2 * (budget κ).env.steps < k`.

## Model and scope

Original library infrastructure (no cited theorem) in this library's static-corruption,
fixed-party, single-session, pull-based UC word model (`#6043`, `#11047`); no equivalence to
interactive Turing machine UC (`[Canetti2020]`) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.ExecReplyBoundedOn`: invariant-guarded encoded
  reply-length bound `≤ rc` on `execMachine π A κ C` across `WordInterface.exec party control`.
* `Cslib.Crypto.Protocols.UC.Computational.unitBoolPort`,
  `Cslib.Crypto.Protocols.UC.Computational.unitPartyPort`,
  `Cslib.Crypto.Protocols.UC.Computational.unitNetPort`,
  `Cslib.Crypto.Protocols.UC.Computational.compNetPort`,
  `Cslib.Crypto.Protocols.UC.Computational.compDummyNetPort`: shared single-session composition
  word ports for `orRepeatHybrid` and `askOnceEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.exec_eq_of_runEq`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_ucWithinCalls_equiv_of_withinEnvControlTime`:
  runtime-to-call-bounded `exec` equivalence for arbitrary `(π, A, C)` under `ExecReplyBoundedOn`.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.of_ucWithinCalls_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.compSim_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.compose_dummy_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.compose_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.compose_concreteEmulates_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.compose_emulatesOn_runtime`: runtime-aware concrete
  dummy lifting, single-child UC composition, and asymptotic `EmulatesOn` recovery.
* `Cslib.Crypto.Protocols.UC.Computational.emulatesOn_orRepeat_bernStep_diag`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_compose_runtime_sharpness`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_compose_runtime_factor_sharpness`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_compose_runtime_threshold_sharpness`: concrete
  runtime composition instantiation (`< 1` and asymptotic `EmulatesOn`) plus `< 1` sharpness,
  non-tautological `< 1` `k`-factor refutation, and `0`-to-`1` threshold collapse at a shared
  polynomial-time runtime schedule for finite-control `askOnceEnv`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for UC emulation and
  composition.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security and resource-mapping reductions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Execution-boundary reply bounds and runtime-to-calls equivalence -/

section ExecBridge

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}

/-- Invariant-guarded reply-length bound `≤ rc` on `execMachine π A κ C` at the environment-facing
word interface `WordInterface.exec party control`. -/
@[expose] def ExecReplyBoundedOn
    (party : WordPort (Fin n × In) (Option Out)) (control : WordPort AdvQ AdvR)
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (rc : ℕ) : Prop :=
  ∃ inv : (execMachine π A κ C).State → Prop,
    (∀ s ∈ (execMachine π A κ C).init.eval.support, inv s) ∧
    (∀ q s x, inv s →
      x ∈ (Machine.closeEval (((execMachine π A κ C).handle q).run s)).support →
      ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ inv x.2)

/-- Unconditional `ExecReplyBoundedOn` when every encoded reply at
`WordInterface.exec party control` fits within `rc` bits regardless of machine state. -/
theorem execReplyBoundedOn_of_forall
    {party : WordPort (Fin n × In) (Option Out)} {control : WordPort AdvQ AdvR}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {rc : ℕ}
    (h : ∀ q (r : execSpec n In Out AdvQ AdvR q),
      ((WordInterface.exec party control).reply q r).length ≤ rc) :
    ExecReplyBoundedOn party control π A κ C rc :=
  ⟨fun _ => True, fun _ _ => trivial, fun q _ x _ _ => ⟨h q x.1, trivial⟩⟩

/-- Pointwise `exec` equality whenever `Z` and `Z'` induce identical `Prod.fst` run distributions
against every stateful oracle preserving a `≤ rc` reply-length invariant and `(π, A)` satisfies
`ExecReplyBoundedOn ... rc`. Works for arbitrary protocols and adversaries, including randomized
initial states. -/
theorem exec_eq_of_runEq
    {party : WordPort (Fin n × In) (Option Out)} {control : WordPort AdvQ AdvR}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) {rc : ℕ}
    {Z Z' : Environment n In Out AdvQ AdvR}
    (hbd : ExecReplyBoundedOn party control π A κ C rc)
    (hEq : ∀ {σ : Type}
      (oracle : (q : (Fin n × In) ⊕ AdvQ) → StateT σ PMF (execSpec n In Out AdvQ AdvR q))
      (inv : σ → Prop),
      (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
        ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ inv x.2) →
      ∀ s, inv s →
        (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
          (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst) :
    (exec π A C Z κ z).eval = (exec π A C Z' κ z).eval := by
  obtain ⟨inv, hinit, hstep⟩ := hbd
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun s => ?_
  by_cases hs : (execMachine π A κ C).init.eval s = 0
  · simp only [hs, zero_mul]
  · rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom,
      hEq _ inv (fun q s hinv x hx => hstep q s x hinv hx) s
        (hinit s (by simpa only [PMF.mem_support_iff] using hs))]

/-- **Uniform runtime-to-`ucWithinCalls` execution bridge:** from `WithinEnvControlTime` at `κ` and
`rc ≤ replyCap`, extract one call-bounded environment `Z'` making at most `2 * b.steps` total
calls (`ucWithinCalls κ (2 * b.steps)`) whose `exec π A C Z κ z` output law agrees with `Z'` for
EVERY `(C, π, A)` satisfying `ExecReplyBoundedOn ... rc` and EVERY `z` with `z.length ≤ auxLen`. -/
theorem exists_ucWithinCalls_equiv_of_withinEnvControlTime
    {party : WordPort (Fin n × In) (Option Out)} {control : WordPort AdvQ AdvR}
    {κ replyCap auxLen rc : ℕ} {b : StageControlBudget} {Z : Environment n In Out AdvQ AdvR}
    (hZ : WithinEnvControlTime party control κ replyCap auxLen b Z)
    (hrc : rc ≤ replyCap) :
    ∃ Z' : Environment n In Out AdvQ AdvR,
      (∀ C' z', ucWithinCalls κ (2 * b.steps) ⟨C', Z', z'⟩) ∧
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.steps) ∧
      ∀ {NetQ NetR : Type} (C : Finset (Fin n)) (π : Protocol n In Out NetQ NetR)
        (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (z : List Bool),
        z.length ≤ auxLen → ExecReplyBoundedOn party control π A κ C rc →
        (exec π A C Z κ z).eval = (exec π A C Z' κ z).eval := by
  obtain ⟨Z', hCalls, hExt, hEq⟩ :=
    exists_queryBounded_equiv_of_withinEnvControlTime hZ hrc
  exact ⟨Z', fun _ z' => hCalls κ z', hExt, fun {_ _} C π A z hz hbd =>
    exec_eq_of_runEq π A C κ z hbd (hEq z hz)⟩

end ExecBridge

/-! ### 2. `ucWithinCalls`-to-`RuntimeBudget` bridges and concrete UC composition -/

section ConcreteRuntimeBridge

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}

/-- **Bridge from call-bounded `ucWithinCalls` security to `RuntimeBudget` `ConcreteWitness`:**
any `Game.IndistinguishableWithin (ucGame X A) (ucGame F S) ucWithinCalls ε` bound lifts to a
`ConcreteWitness` on `ConcreteProfile.ofRuntime` with error `fun κ b => ε κ (2 * b.env.steps)`
whenever admitted executions satisfy `ExecReplyBoundedOn ... (minCap₁ κ)`. -/
theorem ConcreteWitness.of_ucWithinCalls_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {ε : ℕ → ℕ → ℝ≥0}
    (hInd : Game.IndistinguishableWithin (ucGame X A) (ucGame F S) ucWithinCalls ε)
    (hsim : t.Eligible control S)
    (hcarry : ∀ κ b C Z draw, p.tester A C Z → minCap₁ κ ≤ b.replyCap →
      WithinRuntime party control κ b Z draw → t.tester S C Z ∧ minCap₂ κ ≤ b.replyCap)
    (hbdX : ∀ κ C Z, p.tester A C Z → ExecReplyBoundedOn party control X A κ C (minCap₁ κ))
    (hbdF : ∀ κ C Z, p.tester A C Z → ExecReplyBoundedOn party control F S κ C (minCap₁ κ)) :
    ConcreteWitness (ConcreteProfile.ofRuntime party control p minCap₁)
      (ConcreteProfile.ofRuntime party control t minCap₂) X F A S
      (fun _ b => b) (fun κ b => ε κ (2 * b.env.steps)) := by
  refine ⟨hsim, fun κ b C Z draw ⟨hpT, hcap, hRun⟩ => ?_,
    fun κ b C Z draw ⟨hpT, hcap, hEnv, _, hAux⟩ => ?_⟩
  · have hc := hcarry κ b C Z draw hpT hcap hRun
    exact ⟨hc.1, hc.2, hRun⟩
  · obtain ⟨Z', hCalls, _, hEq⟩ :=
      exists_ucWithinCalls_equiv_of_withinEnvControlTime hEnv hcap
    refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
    rw [hEq C X A z (hAux z hz) (hbdX κ C Z hpT), hEq C F S z (hAux z hz) (hbdF κ C Z hpT)]
    exact hInd κ (2 * b.env.steps) ⟨C, Z', z⟩ (hCalls C z)

/-- **Runtime-aware black-box dummy-to-general lifting (`compSim`):** lifts a call-bounded dummy
emulation bound `(S_D, qD, ε)` to any adversary `A` of call budget `qA` on
`ConcreteProfile.ofRuntime`, certifying both `compSim S_D A`'s call budget
`ucCompSimBound (qD κ) (qA κ)` and concrete runtime distinguishing error
`fun κ b => ε κ (ucAbsorbBound (2 * b.env.steps) (qA κ))`. -/
theorem compSim_concreteWitness_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {π : Protocol n I O N₁ R₁} {φ : Protocol n I O N₂ R₂}
    {S_D : Adversary n (RoutedNetQ n I N₁) (RoutedNetR O R₁)
      (RoutedNetQ n I N₂) (RoutedNetR O R₂)}
    {A : ExecAdversary n I O N₁ R₁ Q R}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hsim : t.Eligible control (compSim S_D A))
    (hcarry : ∀ κ b C Z draw, p.tester A C Z → minCap₁ κ ≤ b.replyCap →
      WithinRuntime party control κ b Z draw →
      t.tester (compSim S_D A) C Z ∧ minCap₂ κ ≤ b.replyCap)
    (hbdReal : ∀ κ C Z, p.tester A C Z → ExecReplyBoundedOn party control π A κ C (minCap₁ κ))
    (hbdIdeal : ∀ κ C Z, p.tester A C Z →
      ExecReplyBoundedOn party control φ (compSim S_D A) κ C (minCap₁ κ)) :
    (∀ κ C, ((compSim S_D A) κ C).IsBounded (ucCompSimBound (qD κ) (qA κ))) ∧
      ConcreteWitness (ConcreteProfile.ofRuntime party control p minCap₁)
        (ConcreteProfile.ofRuntime party control t minCap₂) π φ A (compSim S_D A)
        (fun _ b => b) (fun κ b => ε κ (ucAbsorbBound (2 * b.env.steps) (qA κ))) := by
  obtain ⟨hbdSim, hInd⟩ := compSim_indistinguishableWithin hSD hReal A hA
  exact ⟨hbdSim,
    ConcreteWitness.of_ucWithinCalls_runtime hInd hsim hcarry hbdReal hbdIdeal⟩

end ConcreteRuntimeBridge

section ConcreteRuntimeComposition

variable {n : ℕ} {I O N B J K NQ₁ NR₁ NQ₂ NR₂ Q R : Type}

/-- **Runtime-aware dummy-adversary single-session UC composition (`compose` + `hybridSim`):**
lifts a call-bounded dummy emulation bound `(S_D, ε)` through a hybrid protocol `ρ` of call budget
`qρ`, yielding a `ConcreteWitness` on `ConcreteProfile.ofRuntime` with composed runtime error
`fun κ b => ε κ (ucAbsorbBound (2 * b.env.steps) (qρ κ))`. -/
theorem compose_dummy_concreteWitness_runtime
    {party : WordPort (Fin n × I) (Option O)}
    {control : WordPort (RoutedNetQ n I (N ⊕ RoutedNetQ n J NQ₁))
      (RoutedNetR O (B ⊕ RoutedNetR K NR₁))}
    {p : Profile n I O (N ⊕ RoutedNetQ n J NQ₁) (B ⊕ RoutedNetR K NR₁)
      (RoutedNetQ n I (N ⊕ RoutedNetQ n J NQ₁)) (RoutedNetR O (B ⊕ RoutedNetR K NR₁))}
    {t : Profile n I O (N ⊕ RoutedNetQ n J NQ₂) (B ⊕ RoutedNetR K NR₂)
      (RoutedNetQ n I (N ⊕ RoutedNetQ n J NQ₁)) (RoutedNetR O (B ⊕ RoutedNetR K NR₁))}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {ρ : HybridProtocol n I O N B J K}
    {π : Protocol n J K NQ₁ NR₁} {φ : Protocol n J K NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n J NQ₁) (RoutedNetR K NR₁)
      (RoutedNetQ n J NQ₂) (RoutedNetR K NR₂)}
    {qρ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (hsim : t.Eligible control (hybridSim S_D))
    (hcarry : ∀ κ b C Z draw,
      p.tester (dummyAdversary n _ _) C Z → minCap₁ κ ≤ b.replyCap →
      WithinRuntime party control κ b Z draw →
      t.tester (hybridSim S_D) C Z ∧ minCap₂ κ ≤ b.replyCap)
    (hbdReal : ∀ κ C Z, p.tester (dummyAdversary n _ _) C Z →
      ExecReplyBoundedOn party control (UC.compose ρ π) (dummyAdversary n _ _) κ C (minCap₁ κ))
    (hbdIdeal : ∀ κ C Z, p.tester (dummyAdversary n _ _) C Z →
      ExecReplyBoundedOn party control (UC.compose ρ φ) (hybridSim S_D) κ C (minCap₁ κ)) :
    ConcreteWitness (ConcreteProfile.ofRuntime party control p minCap₁)
      (ConcreteProfile.ofRuntime party control t minCap₂)
      (UC.compose ρ π) (UC.compose ρ φ) (dummyAdversary n _ _) (hybridSim S_D)
      (fun _ b => b) (fun κ b => ε κ (ucAbsorbBound (2 * b.env.steps) (qρ κ))) :=
  ConcreteWitness.of_ucWithinCalls_runtime (compose_dummy_indistinguishableWithin hρ hReal)
    hsim hcarry hbdReal hbdIdeal

/-- **Runtime-aware single-session UC composition against every call-bounded adversary:** combines
`CompositionConcrete.compose_indistinguishableWithin` with `of_ucWithinCalls_runtime`, certifying
both `compSim (hybridSim S_D) A`'s call budget `ucCompSimBound (qD κ + 1) (qA κ)` and concrete
runtime distinguishing error `fun κ b => ε κ (ucAbsorbBound (ucAbsorbBound (2 * b.env.steps)
(qA κ)) (qρ κ))`. -/
theorem compose_concreteWitness_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O (N ⊕ RoutedNetQ n J NQ₁) (B ⊕ RoutedNetR K NR₁) Q R}
    {t : Profile n I O (N ⊕ RoutedNetQ n J NQ₂) (B ⊕ RoutedNetR K NR₂) Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {ρ : HybridProtocol n I O N B J K}
    {π : Protocol n J K NQ₁ NR₁} {φ : Protocol n J K NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n J NQ₁) (RoutedNetR K NR₁)
      (RoutedNetQ n J NQ₂) (RoutedNetR K NR₂)}
    {A : ExecAdversary n I O (N ⊕ RoutedNetQ n J NQ₁) (B ⊕ RoutedNetR K NR₁) Q R}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hsim : t.Eligible control (compSim (hybridSim S_D) A))
    (hcarry : ∀ κ b C Z draw, p.tester A C Z → minCap₁ κ ≤ b.replyCap →
      WithinRuntime party control κ b Z draw →
      t.tester (compSim (hybridSim S_D) A) C Z ∧ minCap₂ κ ≤ b.replyCap)
    (hbdReal : ∀ κ C Z, p.tester A C Z →
      ExecReplyBoundedOn party control (UC.compose ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ κ C Z, p.tester A C Z →
      ExecReplyBoundedOn party control (UC.compose ρ φ) (compSim (hybridSim S_D) A) κ C
        (minCap₁ κ)) :
    (∀ κ C, ((compSim (hybridSim S_D) A) κ C).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      ConcreteWitness (ConcreteProfile.ofRuntime party control p minCap₁)
        (ConcreteProfile.ofRuntime party control t minCap₂)
        (UC.compose ρ π) (UC.compose ρ φ) A (compSim (hybridSim S_D) A)
        (fun _ b => b)
        (fun κ b => ε κ (ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ))) := by
  obtain ⟨hbdSim, hInd⟩ := compose_indistinguishableWithin hρ hSD hReal A hA
  exact ⟨hbdSim, ConcreteWitness.of_ucWithinCalls_runtime hInd hsim hcarry hbdReal hbdIdeal⟩

/-- **Runtime-aware `ConcreteEmulates` under single-session UC composition:** packages
`compose_concreteWitness_runtime` uniformly across every adversary eligible under `p`. -/
theorem compose_concreteEmulates_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O (N ⊕ RoutedNetQ n J NQ₁) (B ⊕ RoutedNetR K NR₁) Q R}
    {t : Profile n I O (N ⊕ RoutedNetQ n J NQ₂) (B ⊕ RoutedNetR K NR₂) Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {ρ : HybridProtocol n I O N B J K}
    {π : Protocol n J K NQ₁ NR₁} {φ : Protocol n J K NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n J NQ₁) (RoutedNetR K NR₁)
      (RoutedNetQ n J NQ₂) (RoutedNetR K NR₂)}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (hA : ∀ A, p.Eligible control A → ∀ κ C, (A κ C).IsBounded (qA κ))
    (hsim : ∀ A, p.Eligible control A → t.Eligible control (compSim (hybridSim S_D) A))
    (hcarry : ∀ A, p.Eligible control A → ∀ κ b C Z draw, p.tester A C Z →
      minCap₁ κ ≤ b.replyCap → WithinRuntime party control κ b Z draw →
      t.tester (compSim (hybridSim S_D) A) C Z ∧ minCap₂ κ ≤ b.replyCap)
    (hbdReal : ∀ A, p.Eligible control A → ∀ κ C Z, p.tester A C Z →
      ExecReplyBoundedOn party control (UC.compose ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ A, p.Eligible control A → ∀ κ C Z, p.tester A C Z →
      ExecReplyBoundedOn party control (UC.compose ρ φ) (compSim (hybridSim S_D) A) κ C
        (minCap₁ κ)) :
    ConcreteEmulates (ConcreteProfile.ofRuntime party control p minCap₁)
      (ConcreteProfile.ofRuntime party control t minCap₂)
      (UC.compose ρ π) (UC.compose ρ φ)
      (fun _ b => b)
      (fun κ b => ε κ (ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ))) :=
  fun A hpA =>
    ⟨compSim (hybridSim S_D) A,
      (compose_concreteWitness_runtime hρ hSD hReal (hA A hpA) (hsim A hpA) (hcarry A hpA)
        (hbdReal A hpA) (hbdIdeal A hpA)).2⟩

/-- **Asymptotic `EmulatesOn` recovery from runtime-aware UC composition:** whenever `minCap₁`,
`qA`, and `qρ` are polynomially bounded and `ε` is negligible along every polynomially bounded
call schedule, `compose_concreteEmulates_runtime` collapses via
`ConcreteEmulates.toEmulatesOn_runtime` directly to asymptotic `UC.Computational.EmulatesOn`. -/
theorem compose_emulatesOn_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O (N ⊕ RoutedNetQ n J NQ₁) (B ⊕ RoutedNetR K NR₁) Q R}
    {t : Profile n I O (N ⊕ RoutedNetQ n J NQ₂) (B ⊕ RoutedNetR K NR₂) Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {ρ : HybridProtocol n I O N B J K}
    {π : Protocol n J K NQ₁ NR₁} {φ : Protocol n J K NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n J NQ₁) (RoutedNetR K NR₁)
      (RoutedNetQ n J NQ₂) (RoutedNetR K NR₂)}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hcap : PolynomiallyBounded minCap₁)
    (hqρ : PolynomiallyBounded qρ)
    (hqA : PolynomiallyBounded qA)
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (hA : ∀ A, p.Eligible control A → ∀ κ C, (A κ C).IsBounded (qA κ))
    (hsim : ∀ A, p.Eligible control A → t.Eligible control (compSim (hybridSim S_D) A))
    (hcarry : ∀ A, p.Eligible control A → ∀ κ b C Z draw, p.tester A C Z →
      minCap₁ κ ≤ b.replyCap → WithinRuntime party control κ b Z draw →
      t.tester (compSim (hybridSim S_D) A) C Z ∧ minCap₂ κ ≤ b.replyCap)
    (hbdReal : ∀ A, p.Eligible control A → ∀ κ C Z, p.tester A C Z →
      ExecReplyBoundedOn party control (UC.compose ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ A, p.Eligible control A → ∀ κ C Z, p.tester A C Z →
      ExecReplyBoundedOn party control (UC.compose ρ φ) (compSim (hybridSim S_D) A) κ C
        (minCap₁ κ))
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun κ => ε κ (q κ)) :
    EmulatesOn party control p t (UC.compose ρ π) (UC.compose ρ φ) := by
  refine (compose_concreteEmulates_runtime hρ hSD hReal hA hsim hcarry hbdReal
    hbdIdeal).toEmulatesOn_runtime hcap fun budget hpoly => hneg _ ?_
  have hsteps : PolynomiallyBounded fun κ => 2 * (budget κ).env.steps :=
    (PolynomiallyBounded.const 2).mul hpoly.env_poly.steps_poly
  have h1 : PolynomiallyBounded fun κ => ucAbsorbBound (2 * (budget κ).env.steps) (qA κ) := by
    unfold ucAbsorbBound
    exact ((hqA.add (.const 1)).add (hsteps.mul (hqA.add (.const 2))))
  unfold ucAbsorbBound
  exact ((hqρ.add (.const 1)).add (h1.mul (hqρ.add (.const 2))))

end ConcreteRuntimeComposition

/-! ### 3. Runtime composition instantiation and parameterized `< 1` sharpness -/

section RuntimeCompositionSharpness

/-- Single-party unit-input / Boolean-output wire port for `orRepeatHybrid` and `askOnceEnv`. -/
@[expose] def unitBoolPort : WordPort Unit Bool :=
  ⟨encUnit, Decoder.unit, encBool, Decoder.bool⟩

/-- Party port for single-party `Unit → Option Bool` protocols (`bernStepProto`, `thresholdProto`,
and `orRepeatHybrid`). -/
@[expose] def unitPartyPort : WordPort (Fin 1 × Unit) (Option Bool) :=
  WordPort.party unitBoolPort

/-- Routed network port for single-party `Unit → Bool` protocols (`bernStepProto`, `falseStepProto`,
`thresholdProto`, `falseCountProto`). -/
@[expose] def unitNetPort : WordPort (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum unitPartyPort UCSharpnessInternal.unitPort

/-- Routed network port for `UC.compose (orRepeatHybrid k) π`. -/
@[expose] def compNetPort :
    WordPort (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit) :=
  WordPort.sum UCSharpnessInternal.unitPort unitNetPort

/-- Dummy-adversary control port for `UC.compose (orRepeatHybrid k) π`. -/
@[expose] def compDummyNetPort :
    WordPort (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) :=
  WordPort.sum unitPartyPort compNetPort

private theorem dummyAdversary_isBounded {m : ℕ} {NetQ NetR : Type} (κ : ℕ) (C : Finset (Fin m)) :
    (dummyAdversary m NetQ NetR κ C).IsBounded 1 :=
  ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le 1), fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem length_compExecReply_le {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR)
    {rcAdv : ℕ} (hadv : ∀ r : AdvR, (adv.reply r).length ≤ rcAdv)
    (q : (Fin 1 × Unit) ⊕ AdvQ)
    (r : execSpec 1 Unit Bool AdvQ AdvR q) :
    ((WordInterface.exec unitPartyPort adv).reply q r).length ≤ max 2 rcAdv := by
  have hopt : ∀ o : Option Bool, (encSilentOption encBool o).length ≤ 2 := by
    rintro (_ | (_ | _)) <;> decide
  rcases q with ⟨_, _⟩ | _
  · exact (hopt r).trans (le_max_left _ _)
  · exact (hadv r).trans (le_max_right _ _)

private theorem length_compDummyNetReply_le :
    ∀ r : RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit),
      (compDummyNetPort.reply r).length ≤ 5 := fun
  | .inl none => by decide
  | .inl (some false) => by decide
  | .inl (some true) => by decide
  | .inr (.inl ()) => by decide
  | .inr (.inr (.inl none)) => by decide
  | .inr (.inr (.inl (some false))) => by decide
  | .inr (.inr (.inl (some true))) => by decide
  | .inr (.inr (.inr ())) => by decide

private theorem compNet_execReplyBoundedOn {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {rcAdv : ℕ} (hrcAdv : ∀ r : AdvR, (control.reply r).length ≤ rcAdv)
    (π : Protocol 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit))
    (B : ExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 1)) :
    ExecReplyBoundedOn unitPartyPort control π B κ C (max 2 rcAdv) :=
  execReplyBoundedOn_of_forall π B κ C (length_compExecReply_le control hrcAdv)

private theorem unitNet_dummy_execReplyBoundedOn (π : Protocol 1 Unit Bool Unit Unit) (κ : ℕ)
    (C : Finset (Fin 1)) :
    ExecReplyBoundedOn unitPartyPort unitNetPort π
      (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)) κ C 3 := by
  refine execReplyBoundedOn_of_forall π _ κ C fun q r => ?_
  have hopt : ∀ o : Option Bool, (encSilentOption encBool o).length ≤ 3 := fun
    | none => by decide
    | some false => by decide
    | some true => by decide
  have hnet : ∀ x : Option Bool ⊕ Unit,
      (encSum (encSilentOption encBool) encUnit x).length ≤ 3 := fun
    | .inl none => by decide
    | .inl (some false) => by decide
    | .inl (some true) => by decide
    | .inr () => by decide
  rcases q with ⟨_, _⟩ | _
  · exact hopt r
  · exact hnet r

private theorem unitNet_dummy_concreteWitness_of_withinCalls
    {X F : Protocol 1 Unit Bool Unit Unit} {ε : ℕ → ℕ → ℝ≥0}
    (hInd : Game.IndistinguishableWithin (ucDummyGame X)
      (ucGame F (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
      ucWithinCalls ε) :
    let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    let pSub := ConcreteProfile.ofRuntime unitPartyPort unitNetPort
      (Profile.all unitNetPort) (fun _ => 3)
    ConcreteWitness pSub pSub X F dummySub dummySub (fun _ b => b)
      (fun κ b => ε κ (2 * b.env.steps)) :=
  ConcreteWitness.of_ucWithinCalls_runtime
    (p := Profile.all unitNetPort) (t := Profile.all unitNetPort)
    (minCap₁ := fun _ => 3) (minCap₂ := fun _ => 3)
    hInd ⟨Adversary.isPPT_dummyAdversary 1 unitNetPort, trivial⟩
    (fun _ _ _ _ _ h hcap _ => ⟨h, hcap⟩)
    (fun κ C _ _ => unitNet_dummy_execReplyBoundedOn _ κ C)
    (fun κ C _ _ => unitNet_dummy_execReplyBoundedOn _ κ C)

private theorem isPPT_compSim_hybridSim_dummySub {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      AdvQ AdvR}
    (hAPPT : A.IsPPT compDummyNetPort control) :
    (compSim (hybridSim (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
      A).IsPPT compDummyNetPort control := by
  let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
  have hdummyPPT : dummySub.IsPPT unitNetPort unitNetPort :=
    Adversary.isPPT_dummyAdversary 1 unitNetPort
  have hhybPPT : (hybridSim dummySub).IsPPT compDummyNetPort compDummyNetPort :=
    hdummyPPT.hybridSim unitPartyPort UCSharpnessInternal.unitPort
  have hhybBd : Machine.IsReplyBounded (hybridSim dummySub)
      (WordInterface.net compDummyNetPort) (WordInterface.net compDummyNetPort) :=
    ⟨fun _ => 5, PolyBounded.const 5, fun _ _ _ x _ => length_compDummyNetReply_le x.1⟩
  exact Machine.IsPPTFamily.comp_of_replyBounded_subsingleton hAPPT hhybPPT hhybBd
    fun _ _ => ⟨fun a b => by
      cases a
      cases b
      rfl⟩

/-- The one-query party environment `askOnceEnv` is strict PPT over `unitPartyPort` and every
adversary control port `adv`. -/
theorem isPPT_askOnceEnv {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (askOnceEnv (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT unitPartyPort adv := by
  let iface := WordInterface.exec unitPartyPort adv
  have hcall := iface.isOraclePPTOn_lowerWith_query
    (input := encEnvParam)
    (query := fun _ : EnvParam => (Sum.inl ((0 : Fin 1), ()) : (Fin 1 × Unit) ⊕ AdvQ))
    (limit := fun e : EnvParam => e.replyBound)
    (by
      change ComputableInPolyTime (fun _ : EnvParam => (Sum.inl () : iface.Channel))
        encEnvParam (encFinite iface.Channel)
      realize_ppt)
    (by
      change ComputableInPolyTime
        (fun _ : EnvParam => encProd (encFinEnum (Fin 1)) encUnit ((0 : Fin 1), ()))
        encEnvParam encBits
      realize_ppt)
    (by realize_ppt)
  have hdec : ComputableInPolyTime
      (fun w : List Bool => (unitPartyPort.replyDecoder.decode w).getD false)
      encBits encBool := by
    have h1 := unitPartyPort.replyDecoder.computableInPolyTime
    have h2 : ComputableInPolyTime (fun o : Option Bool => o.getD false)
        unitPartyPort.reply encBool := by
      change ComputableInPolyTime (fun o : Option Bool => o.getD false)
        (encSilentOption encBool) encBool
      exact ComputableInPolyTime.optionGetDWithInput
        ComputableInPolyTime.id' (ComputableInPolyTime.const false)
    exact h2.comp h1
  refine (hcall.map hdec).congr fun e State oracle s => ?_
  have hdecEq : ∀ x,
      unitPartyPort.replyDecoder.decode (iface.reply (.inl ((0 : Fin 1), ())) x) = x :=
    unitPartyPort.replyDecoder.decode_enc
  simp only [askOnceEnv, map_eq_bind_pure_comp, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_pure, bind_assoc, pure_bind, Function.comp_def, hdecEq]
  rfl

private theorem askOnceEnv_runtime_witness {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR)
    (minCap : ℕ) :
    let draw : Sampler := fun _ => pure []
    ∃ budget : ℕ → RuntimeBudget,
      IsPPTOn encUnary encBits draw ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, minCap ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime unitPartyPort adv κ (budget κ) askOnceEnv draw) := by
  let draw : Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  obtain ⟨budget, hpoly, hcap, hrun⟩ :=
    exists_polyRuntimeSchedule (isPPT_askOnceEnv adv) hdraw (fun _ => minCap) (.const minCap)
  exact ⟨budget, hdraw, hpoly, hcap, hrun⟩

/-- Positive runtime concrete witness for `UC.compose (orRepeatHybrid k) (bernStepProto L)` vs
`falseStepProto` against any `IsBounded` strict-PPT adversary `A` (`qA`) with `rcAdv`-bounded
control replies. -/
theorem orRepeat_bernStep_concreteWitness_runtime (k L : ℕ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      AdvQ AdvR}
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hAPPT : A.IsPPT compDummyNetPort control)
    {rcAdv : ℕ} (hrcAdv : ∀ r : AdvR, (control.reply r).length ≤ rcAdv) :
    let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    let p := ConcreteProfile.ofRuntime unitPartyPort control (Profile.all compDummyNetPort)
      (fun _ => max 2 rcAdv)
    ConcreteWitness p p
      (UC.compose (orRepeatHybrid k) (bernStepProto L))
      (UC.compose (orRepeatHybrid k) falseStepProto) A (compSim (hybridSim dummySub) A)
      (fun _ b => b)
      (fun κ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) k : ℝ≥0) *
          ((1 : ℝ≥0) / 2 ^ L))) := by
  have hsim : (Profile.all compDummyNetPort).Eligible control
      (compSim (hybridSim (dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))) A) :=
    ⟨isPPT_compSim_hybridSim_dummySub control hAPPT, trivial⟩
  exact (compose_concreteWitness_runtime
    (p := Profile.all compDummyNetPort) (t := Profile.all compDummyNetPort)
    (minCap₁ := fun _ => max 2 rcAdv) (minCap₂ := fun _ => max 2 rcAdv)
    (fun κ C => orRepeatHybrid_isBounded k κ C)
    (fun κ C => dummyAdversary_isBounded κ C)
    (bernStepProto_dummy_indistinguishableWithin L)
    hA hsim (fun _ _ _ _ _ h hcap _ => ⟨h, hcap⟩)
    (fun κ C _ _ => compNet_execReplyBoundedOn control hrcAdv _ _ κ C)
    (fun κ C _ _ => compNet_execReplyBoundedOn control hrcAdv _ _ κ C)).2

/-- **Asymptotic `EmulatesOn` corollary recovered from `compose_emulatesOn_runtime`:** for any
fixed `k : ℕ`, `UC.compose (orRepeatHybrid k) (fun κ C => bernStepProto (κ + k) κ C)`
asymptotically emulates `UC.compose (orRepeatHybrid k) falseStepProto` under every strict-PPT
adversary with a polynomially bounded query schedule and bounded control replies. -/
theorem emulatesOn_orRepeat_bernStep_diag (k : ℕ) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {rcAdv : ℕ} (hrcAdv : ∀ r : AdvR, (control.reply r).length ≤ rcAdv) :
    let p : Profile 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
        AdvQ AdvR :=
      ⟨compDummyNetPort,
        fun A => ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧ ∀ κ C, (A κ C).IsBounded (q κ),
        fun _ _ _ => True⟩
    EmulatesOn unitPartyPort control p p
      (UC.compose (orRepeatHybrid k) (fun κ C => bernStepProto (κ + k) κ C))
      (UC.compose (orRepeatHybrid k) falseStepProto) := by
  intro p A ⟨hAPPT, qA, hqA, hA⟩
  let p₀ : Profile 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      AdvQ AdvR :=
    ⟨compDummyNetPort, fun B => ∀ κ C, (B κ C).IsBounded (qA κ), fun _ _ _ => True⟩
  let t₀ : Profile 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      AdvQ AdvR :=
    ⟨compDummyNetPort, fun B => ∀ κ C, (B κ C).IsBounded (ucCompSimBound 2 (qA κ)),
      fun _ _ _ => True⟩
  have hE : EmulatesOn unitPartyPort control p₀ t₀
      (UC.compose (orRepeatHybrid k) (fun κ C => bernStepProto (κ + k) κ C))
      (UC.compose (orRepeatHybrid k) falseStepProto) :=
    compose_emulatesOn_runtime
      (minCap₁ := fun _ => max 2 rcAdv) (minCap₂ := fun _ => max 2 rcAdv)
      (.const _) (.const k) hqA
      (fun κ C => orRepeatHybrid_isBounded k κ C)
      (fun κ C => dummyAdversary_isBounded κ C)
      (fun κ qZ test hZ => bernStepProto_dummy_indistinguishableWithin (κ + k) κ qZ test hZ)
      (fun _ h => h.2)
      (fun B hB => ⟨isPPT_compSim_hybridSim_dummySub control hB.1, fun κ C =>
        Machine.IsBounded.comp (hB.2 κ C)
          (hybridSim_isBounded_at (dummyAdversary_isBounded κ C))⟩)
      (fun _ _ _ _ _ _ _ _ h _ => ⟨trivial, h⟩)
      (fun _ _ κ C _ _ => compNet_execReplyBoundedOn control hrcAdv _ _ κ C)
      (fun _ _ κ C _ _ => compNet_execReplyBoundedOn control hrcAdv _ _ κ C)
      (fun q hq =>
        (negligible_inv_two_pow_of_le (fun κ => Nat.le_add_right κ k)).polynomiallyBounded_mul hq)
  obtain ⟨S, hSElig, _, hClose⟩ := hE A ⟨hAPPT, hA⟩
  have hqS : PolynomiallyBounded (fun κ => ucCompSimBound 2 (qA κ)) := by
    unfold ucCompSimBound
    exact (hqA.mul (.const 3)).add (.const 2)
  exact ⟨S, ⟨hSElig.1, _, hqS, hSElig.2⟩,
    fun C Z ⟨hZPPT, _⟩ => ⟨hZPPT, trivial⟩,
    fun C Z ⟨hZPPT, _⟩ => hClose C Z ⟨hZPPT, trivial⟩⟩

private theorem withinAuxLen_zero_const_nil (κ : ℕ) :
    WithinAuxLen κ 0 (fun _ => pure ([] : List Bool)) := fun z hz => by
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
  simp only [hz, List.length_nil, le_refl]

private theorem sampled_askOnceEnv_compose_bernStep_advantage (k L : ℕ)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    Game.advantage
        (sampled
          (exec (UC.compose (orRepeatHybrid k) (bernStepProto L)) (dummyAdversary 1 _ _) ∅
            askOnceEnv)
          (fun _ => pure []) κ)
        (sampled
          (exec (UC.compose (orRepeatHybrid k) falseStepProto) S ∅ askOnceEnv)
          (fun _ => pure []) κ) =
      1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := by
  rw [sampled_eq_eval_empty_of_withinAuxLen_zero _ (withinAuxLen_zero_const_nil κ),
    sampled_eq_eval_empty_of_withinAuxLen_zero _ (withinAuxLen_zero_const_nil κ)]
  exact advantage_compose_bernStep_eq k L S κ

/-- **Parameterized `< 1` runtime composition sharpness witness:** for every `k ≥ 1` and precision
`L ≥ 1`, instantiating `orRepeat_bernStep_concreteWitness_runtime` on the dummy adversary yields:
1. a positive `ConcreteWitness` for `UC.compose (orRepeatHybrid k) (bernStepProto L)` vs
   `falseStepProto` over `ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
   (Profile.all compDummyNetPort) (fun _ => 5)` with runtime error
   `fun κ b => ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) 1) k : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L))`;
2. an explicit input-oblivious strict-PPT environment `askOnceEnv` and sampler `draw` satisfying
   `WithinRuntime` along a `RuntimeBudget.IsPolynomial` schedule `budget`
   (`5 ≤ (budget κ).replyCap`), attaining exact distinguishing advantage
   `0 < 1 - (1 - 1 / 2 ^ L) ^ k < 1` at every `κ` against every simulator `S`;
3. refutations of every tighter `ConcreteWitness`, `ConcreteEmulates`, asymptotic `Witness`, and
   `EmulatesOn`. -/
theorem exists_compose_runtime_sharpness {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    let dummy := dummyAdversary 1 (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
    let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    let p := ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
      (Profile.all compDummyNetPort) (fun _ => 5)
    ConcreteWitness p p
      (UC.compose (orRepeatHybrid k) (bernStepProto L))
      (UC.compose (orRepeatHybrid k) falseStepProto)
      dummy (compSim (hybridSim dummySub) dummy)
      (fun _ b => b)
      (fun _ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) 1) k : ℝ≥0) *
          ((1 : ℝ≥0) / 2 ^ L))) ∧
    ∃ (Z : Environment 1 Unit Bool
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
      (draw : Sampler) (budget : ℕ → RuntimeBudget),
      Z.IsPPT unitPartyPort compDummyNetPort ∧
      IsPPTOn encUnary encBits draw ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, 5 ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime unitPartyPort compDummyNetPort κ (budget κ) Z draw) ∧
      (∀ (S : ExecAdversary 1 Unit Bool
          (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) (κ : ℕ),
        Game.advantage
          (sampled (exec (UC.compose (orRepeatHybrid k) (bernStepProto L)) dummy ∅ Z) draw κ)
          (sampled (exec (UC.compose (orRepeatHybrid k) falseStepProto) S ∅ Z) draw κ) =
          1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k) ∧
      (0 < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k ∧ 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k < 1) ∧
      (∀ (S : ExecAdversary 1 Unit Bool
          (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
        (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
        (∃ κ, ε κ (budget κ) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k) →
        ¬ ConcreteWitness p p
          (UC.compose (orRepeatHybrid k) (bernStepProto L))
          (UC.compose (orRepeatHybrid k) falseStepProto) dummy S Φ ε) ∧
      (∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
        (∃ κ, ε κ (budget κ) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k) →
        ¬ ConcreteEmulates p p
          (UC.compose (orRepeatHybrid k) (bernStepProto L))
          (UC.compose (orRepeatHybrid k) falseStepProto) Φ ε) ∧
      (∀ (S : ExecAdversary 1 Unit Bool
          (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))),
        ¬ Witness unitPartyPort compDummyNetPort
          (Profile.all compDummyNetPort) (Profile.all compDummyNetPort)
          (UC.compose (orRepeatHybrid k) (bernStepProto L))
          (UC.compose (orRepeatHybrid k) falseStepProto) dummy S) ∧
      ¬ EmulatesOn unitPartyPort compDummyNetPort
        (Profile.all compDummyNetPort) (Profile.all compDummyNetPort)
        (UC.compose (orRepeatHybrid k) (bernStepProto L))
        (UC.compose (orRepeatHybrid k) falseStepProto) := by
  let dummy := dummyAdversary 1 (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
  have hw := orRepeat_bernStep_concreteWitness_runtime k L compDummyNetPort
    (A := dummy) dummyAdversary_isBounded
    (Adversary.isPPT_dummyAdversary 1 compDummyNetPort) length_compDummyNetReply_le
  have h5 : max 2 5 = 5 := by decide
  rw [h5] at hw
  obtain ⟨budget, hdraw, hpoly, hcap, hrun⟩ := askOnceEnv_runtime_witness compDummyNetPort 5
  have hadv := sampled_askOnceEnv_compose_bernStep_advantage k L
  have h1 : (1 : ℝ≥0) / 2 ^ L < 1 := by
    rw [div_lt_one (pow_pos two_pos L)]
    exact_mod_cast (one_lt_two.trans_le (Nat.le_self_pow (Nat.ne_of_gt hL) 2))
  have hbase_pos : (0 : ℝ≥0) < 1 - (1 : ℝ≥0) / 2 ^ L := tsub_pos_of_lt h1
  have hbase_lt : 1 - (1 : ℝ≥0) / 2 ^ L < 1 :=
    tsub_lt_self one_pos (div_pos one_pos (pow_pos two_pos L))
  have hpow_lt : (1 - (1 : ℝ≥0) / 2 ^ L) ^ k < 1 :=
    pow_lt_one₀ hbase_pos.le hbase_lt (Nat.ne_of_gt hk)
  have hpos : 0 < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := tsub_pos_of_lt hpow_lt
  have hlt : 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k < 1 := tsub_lt_self one_pos (pow_pos hbase_pos k)
  have hnotCW : ∀ (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
      (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
      (∃ κ, ε κ (budget κ) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k) →
      ¬ ConcreteWitness
        (ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
          (Profile.all compDummyNetPort) (fun _ => 5))
        (ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
          (Profile.all compDummyNetPort) (fun _ => 5))
        (UC.compose (orRepeatHybrid k) (bernStepProto L))
        (UC.compose (orRepeatHybrid k) falseStepProto) dummy S Φ ε := by
    rintro S Φ ε ⟨κ, hκ⟩
    dsimp only [dummy]
    refine ConcreteWitness.not_of_lt κ (budget κ) ∅ askOnceEnv (fun _ => pure [])
      ⟨trivial, hcap κ, hrun κ⟩ ?_
    rw [hadv S κ]
    exact hκ
  have hnotW : ∀ S,
      ¬ Witness unitPartyPort compDummyNetPort
        (Profile.all compDummyNetPort) (Profile.all compDummyNetPort)
        (UC.compose (orRepeatHybrid k) (bernStepProto L))
        (UC.compose (orRepeatHybrid k) falseStepProto) dummy S := fun S hW => by
    have hlim := hW.close ∅ askOnceEnv ⟨isPPT_askOnceEnv compDummyNetPort, trivial⟩ _ hdraw 0
    dsimp only [dummy] at hlim
    simp only [hadv S, pow_zero, one_mul, tendsto_const_nhds_iff] at hlim
    exact hpos.ne' hlim
  have hA_elig : (Profile.all compDummyNetPort).Eligible compDummyNetPort dummy :=
    ⟨Adversary.isPPT_dummyAdversary 1 compDummyNetPort, trivial⟩
  refine ⟨hw, askOnceEnv, fun _ => pure [], budget, isPPT_askOnceEnv compDummyNetPort,
    hdraw, hpoly, hcap, hrun, hadv, ⟨hpos, hlt⟩, hnotCW,
    fun Φ ε hltε hE =>
      let ⟨S, wS⟩ := hE _ hA_elig
      hnotCW S Φ ε hltε wS,
    hnotW, fun hE =>
      let ⟨S, wS⟩ := hE _ hA_elig
      hnotW S wS⟩

private theorem withinEnvControlTime_mono {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ rc₁ rc₂ aux₁ aux₂ : ℕ} {b₁ b₂ : StageControlBudget} {Z : Environment n I O Q R}
    (h : WithinEnvControlTime party control κ rc₁ aux₁ b₁ Z)
    (hrc : rc₂ ≤ rc₁) (haux : aux₂ ≤ aux₁) (hb : b₁.Le b₂) :
    WithinEnvControlTime party control κ rc₂ aux₂ b₂ Z := by
  obtain ⟨T, k, Control, hfin, M, hk, hcard, hTle, hM⟩ := h
  exact ⟨T, k, Control, hfin, M, hk.trans hb.1, hcard.trans hb.2.1,
    fun rc hrc' z hz' => (hTle rc (hrc'.trans hrc) z (hz'.trans haux)).trans hb.2.2, hM⟩

private theorem askOnceEnv_shared_runtime_witness :
    let draw : Sampler := fun _ => pure []
    ∃ budget : ℕ → RuntimeBudget,
      IsPPTOn encUnary encBits draw ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, 5 ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime unitPartyPort unitNetPort κ (budget κ) askOnceEnv draw) ∧
      (∀ κ, WithinRuntime unitPartyPort compDummyNetPort κ (budget κ) askOnceEnv draw) := by
  obtain ⟨b₁, hdraw, hpoly₁, hcap₁, hrun₁⟩ := askOnceEnv_runtime_witness unitNetPort 5
  obtain ⟨b₂, _, hpoly₂, hcap₂, hrun₂⟩ := askOnceEnv_runtime_witness compDummyNetPort 5
  let budget : ℕ → RuntimeBudget := fun κ =>
    ⟨⟨max (b₁ κ).env.tapes (b₂ κ).env.tapes,
      max (b₁ κ).env.states (b₂ κ).env.states,
      max (b₁ κ).env.steps (b₂ κ).env.steps⟩,
     (b₂ κ).sampler, 5, 0⟩
  have hpoly : RuntimeBudget.IsPolynomial budget :=
    ⟨⟨fun κ => by
        simp only [budget, hpoly₁.env_poly.tapes_const κ, hpoly₂.env_poly.tapes_const κ],
      fun κ => by
        simp only [budget, hpoly₁.env_poly.states_const κ, hpoly₂.env_poly.states_const κ],
      hpoly₁.env_poly.steps_poly.max hpoly₂.env_poly.steps_poly⟩,
     hpoly₂.sampler_poly, .const 5, .const 0⟩
  refine ⟨budget, hdraw, hpoly, fun _ => le_rfl, fun κ => ?_, fun κ => ?_⟩
  · exact ⟨withinEnvControlTime_mono (hrun₁ κ).1 (hcap₁ κ) (Nat.zero_le _)
      ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩,
      (hrun₂ κ).2.1, withinAuxLen_zero_const_nil κ⟩
  · exact ⟨withinEnvControlTime_mono (hrun₂ κ).1 (hcap₂ κ) (Nat.zero_le _)
      ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩,
      (hrun₂ κ).2.1, withinAuxLen_zero_const_nil κ⟩

private theorem mul_one_div_two_pow_lt_one_sub_pow_mono {k L₁ L₂ : ℕ} {c : ℝ≥0}
    (hL : L₁ ≤ L₂)
    (h : c * ((1 : ℝ≥0) / 2 ^ L₁) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L₁) ^ k) :
    c * ((1 : ℝ≥0) / 2 ^ L₂) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L₂) ^ k := by
  have hdiv : ∀ L : ℕ, (1 : ℝ≥0) / 2 ^ L ≤ 1 :=
    fun _ => div_le_self zero_le_one (by exact_mod_cast Nat.one_le_two_pow)
  have hpow : ∀ L : ℕ, (1 - (1 : ℝ≥0) / 2 ^ L) ^ k ≤ 1 :=
    fun _ => pow_le_one₀ zero_le tsub_le_self
  have hgeom : ∀ L : ℕ, (∑ i ∈ Finset.range k, (1 - 1 / (2 : ℝ) ^ L) ^ i) * (1 / (2 : ℝ) ^ L) =
      1 - (1 - 1 / (2 : ℝ) ^ L) ^ k := fun L => by
    simpa only [sub_sub_cancel] using geom_sum_mul_neg (1 - 1 / (2 : ℝ) ^ L) k
  have hR : (c : ℝ) * (1 / (2 : ℝ) ^ L₁) < 1 - (1 - 1 / (2 : ℝ) ^ L₁) ^ k := by
    simpa only [NNReal.coe_sub (hpow L₁), NNReal.coe_pow, NNReal.coe_sub (hdiv L₁),
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat] using
        NNReal.coe_lt_coe.mpr h
  have hc_lt : (c : ℝ) < ∑ i ∈ Finset.range k, (1 - 1 / (2 : ℝ) ^ L₁) ^ i :=
    lt_of_mul_lt_mul_right (hR.trans_eq (hgeom L₁).symm) (by positivity)
  have hbase_le : 1 - 1 / (2 : ℝ) ^ L₁ ≤ 1 - 1 / (2 : ℝ) ^ L₂ := sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hL)) 1
  have hsum_le : ∑ i ∈ Finset.range k, (1 - 1 / (2 : ℝ) ^ L₁) ^ i ≤
      ∑ i ∈ Finset.range k, (1 - 1 / (2 : ℝ) ^ L₂) ^ i :=
    Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hdiv L₁)) hbase_le i
  have hstrict : (c : ℝ) * (1 / (2 : ℝ) ^ L₂) < 1 - (1 - 1 / (2 : ℝ) ^ L₂) ^ k :=
    (mul_lt_mul_of_pos_right (hc_lt.trans_le hsum_le) (by positivity)).trans_eq (hgeom L₂)
  refine NNReal.coe_lt_coe.mp ?_
  simpa only [NNReal.coe_sub (hpow L₂), NNReal.coe_pow, NNReal.coe_sub (hdiv L₂),
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat] using hstrict

/-- **Runtime composition factor sharpness (`c < k`):** for every `k : ℕ` and strict factor
`c < k`, there is a shared polynomial-time `WithinRuntime` schedule `(budget, draw)` inhabiting
both the subroutine profile `pSub` (`unitNetPort`, `minCap = 3`) and the composed profile `p`
(`compDummyNetPort`, `minCap = 5`) via `askOnceEnv` such that at every security parameter `κ` there
exists precision `L ≥ 1` where:
1. `bernStepProto L` vs `falseStepProto` admits a concrete dummy runtime `ConcreteWitness` whose
   error `(2 * (budget κ).env.steps : ℝ≥0) * (1 / 2 ^ L)` is strictly `< 1` at `(κ, budget κ)`;
2. the composed protocol `UC.compose (orRepeatHybrid k)` attains advantage
   `c * (1 / 2 ^ L) < 1 - (1 - 1 / 2 ^ L) ^ k < 1`;
3. no runtime simulator `Φ` achieves `ConcreteEmulates` error `≤ c * (1 / 2 ^ L)` at
   `(κ, budget κ)`. -/
theorem exists_compose_runtime_factor_sharpness (k : ℕ) {c : ℝ≥0} (hc : c < k) :
    let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    let pSub := ConcreteProfile.ofRuntime unitPartyPort unitNetPort
      (Profile.all unitNetPort) (fun _ => 3)
    let p := ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
      (Profile.all compDummyNetPort) (fun _ => 5)
    ∃ (ZSub : Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
      (Z : Environment 1 Unit Bool
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
      (draw : Sampler) (budget : ℕ → RuntimeBudget),
      ZSub.IsPPT unitPartyPort unitNetPort ∧
      Z.IsPPT unitPartyPort compDummyNetPort ∧
      IsPPTOn encUnary encBits draw ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, 5 ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime unitPartyPort unitNetPort κ (budget κ) ZSub draw) ∧
      (∀ κ, WithinRuntime unitPartyPort compDummyNetPort κ (budget κ) Z draw) ∧
      ∀ κ : ℕ, ∃ L : ℕ,
        1 ≤ L ∧
        ConcreteWitness pSub pSub (bernStepProto L) falseStepProto dummySub dummySub
          (fun _ b => b) (fun _ b => (2 * b.env.steps : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
        (2 * (budget κ).env.steps : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L) < 1 ∧
        c * ((1 : ℝ≥0) / 2 ^ L) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k ∧
        1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k < 1 ∧
        ∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
          ε κ (budget κ) ≤ c * ((1 : ℝ≥0) / 2 ^ L) →
          ¬ ConcreteEmulates p p
            (UC.compose (orRepeatHybrid k) (bernStepProto L))
            (UC.compose (orRepeatHybrid k) falseStepProto) Φ ε := by
  obtain ⟨L₀, hL₀⟩ := _root_.NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow hc
  obtain ⟨budget, hdraw, hpoly, hcap, hrunSub, hrunComp⟩ := askOnceEnv_shared_runtime_witness
  refine ⟨askOnceEnv, askOnceEnv, fun _ => pure [], budget, isPPT_askOnceEnv unitNetPort,
    isPPT_askOnceEnv compDummyNetPort, hdraw, hpoly, hcap, hrunSub, hrunComp, fun κ => ?_⟩
  let L : ℕ := max (max L₀ 1) (2 * (budget κ).env.steps)
  have hL1 : 1 ≤ L := (le_max_right L₀ 1).trans (le_max_left _ _)
  have hSubLt : (2 * (budget κ).env.steps : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L) < 1 := by
    rw [mul_one_div, div_lt_one (pow_pos two_pos L)]
    exact_mod_cast (le_max_right _ _ : 2 * (budget κ).env.steps ≤ L).trans_lt Nat.lt_two_pow_self
  have hgap : c * ((1 : ℝ≥0) / 2 ^ L) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k :=
    mul_one_div_two_pow_lt_one_sub_pow_mono ((le_max_left L₀ 1).trans (le_max_left _ _)) hL₀
  have hCompLt : 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k < 1 := by
    have hdiv : (1 : ℝ≥0) / 2 ^ L < 1 := by
      rw [div_lt_one (pow_pos two_pos L)]
      exact_mod_cast (one_lt_two.trans_le (Nat.le_self_pow (Nat.ne_of_gt hL1) 2))
    exact tsub_lt_self one_pos (pow_pos (tsub_pos_of_lt hdiv) k)
  refine ⟨L, hL1, ?_, hSubLt, hgap, hCompLt, fun Φ ε hε hE => ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      unitNet_dummy_concreteWitness_of_withinCalls (bernStepProto_dummy_indistinguishableWithin L)
  · obtain ⟨S, wS⟩ := hE (dummyAdversary 1 _ _)
      ⟨Adversary.isPPT_dummyAdversary 1 compDummyNetPort, trivial⟩
    exact ConcreteWitness.not_of_lt
      (p := ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
        (Profile.all compDummyNetPort) (fun _ => 5))
      κ (budget κ) ∅ askOnceEnv (fun _ => pure []) ⟨trivial, hcap κ, hrunComp κ⟩ (by
        rw [sampled_askOnceEnv_compose_bernStep_advantage]
        exact lt_of_le_of_lt hε hgap) wS

/-- **Runtime composition threshold sharpness (`0`-to-`1` budget collapse):** there is a shared
polynomial-time `WithinRuntime` schedule `(budget, draw)` inhabiting both the subroutine profile
`pSub` (`unitNetPort`, `minCap = 3`) and the composed profile `p` (`compDummyNetPort`,
`minCap = 5`) via `askOnceEnv` such that for every security parameter `κ` and threshold
`k > 2 * (budget κ).env.steps`:
1. `thresholdProto k` vs `falseCountProto` admits a concrete dummy runtime `ConcreteWitness` with
   error `fun _ b => if 2 * b.env.steps < k then 0 else 1`, which evaluates strictly to `0` at the
   inhabited witness budget `(κ, budget κ)`;
2. under `UC.compose (orRepeatHybrid k)`, the exact same schedule `(askOnceEnv, draw, budget)`
   attains distinguishing advantage `1` against every simulator `S`, refuting every
   `ConcreteEmulates` error `< 1` at `(κ, budget κ)`. -/
theorem exists_compose_runtime_threshold_sharpness :
    let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    let pSub := ConcreteProfile.ofRuntime unitPartyPort unitNetPort
      (Profile.all unitNetPort) (fun _ => 3)
    let p := ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
      (Profile.all compDummyNetPort) (fun _ => 5)
    ∃ (ZSub : Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
      (Z : Environment 1 Unit Bool
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
      (draw : Sampler) (budget : ℕ → RuntimeBudget),
      ZSub.IsPPT unitPartyPort unitNetPort ∧
      Z.IsPPT unitPartyPort compDummyNetPort ∧
      IsPPTOn encUnary encBits draw ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, 5 ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime unitPartyPort unitNetPort κ (budget κ) ZSub draw) ∧
      (∀ κ, WithinRuntime unitPartyPort compDummyNetPort κ (budget κ) Z draw) ∧
      ∀ (κ k : ℕ), 2 * (budget κ).env.steps < k →
        ConcreteWitness pSub pSub (thresholdProto k) falseCountProto dummySub dummySub
          (fun _ b => b) (fun _ b => if 2 * b.env.steps < k then 0 else 1) ∧
        (∀ (S : ExecAdversary 1 Unit Bool
            (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
            (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
            (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) (κ' : ℕ),
          Game.advantage
            (sampled (exec (UC.compose (orRepeatHybrid k) (thresholdProto k))
              (dummyAdversary 1 _ _) ∅ Z) draw κ')
            (sampled (exec (UC.compose (orRepeatHybrid k) falseCountProto) S ∅ Z) draw κ') = 1) ∧
        ∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
          ε κ (budget κ) < 1 →
          ¬ ConcreteEmulates p p
            (UC.compose (orRepeatHybrid k) (thresholdProto k))
            (UC.compose (orRepeatHybrid k) falseCountProto) Φ ε := by
  obtain ⟨budget, hdraw, hpoly, hcap, hrunSub, hrunComp⟩ := askOnceEnv_shared_runtime_witness
  refine ⟨askOnceEnv, askOnceEnv, fun _ => pure [], budget, isPPT_askOnceEnv unitNetPort,
    isPPT_askOnceEnv compDummyNetPort, hdraw, hpoly, hcap, hrunSub, hrunComp, fun κ k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hwSub :
      ConcreteWitness
        (ConcreteProfile.ofRuntime unitPartyPort unitNetPort (Profile.all unitNetPort) (fun _ => 3))
        (ConcreteProfile.ofRuntime unitPartyPort unitNetPort (Profile.all unitNetPort) (fun _ => 3))
        (thresholdProto k) falseCountProto
        (dummyAdversary 1 _ _) (dummyAdversary 1 _ _) (fun _ b => b)
        (fun _ b => if 2 * b.env.steps < k then 0 else 1) :=
    unitNet_dummy_concreteWitness_of_withinCalls (thresholdProto_dummy_indistinguishableWithin k)
  have hadv : ∀ S κ',
      Game.advantage
        (sampled (exec (UC.compose (orRepeatHybrid k) (thresholdProto k))
          (dummyAdversary 1 _ _) ∅ askOnceEnv) (fun _ => pure []) κ')
        (sampled (exec (UC.compose (orRepeatHybrid k) falseCountProto) S ∅ askOnceEnv)
          (fun _ => pure []) κ') = 1 := fun S κ' => by
    rw [sampled_eq_eval_empty_of_withinAuxLen_zero _ (withinAuxLen_zero_const_nil κ'),
      sampled_eq_eval_empty_of_withinAuxLen_zero _ (withinAuxLen_zero_const_nil κ')]
    exact advantage_compose_threshold_eq_one hk1 S κ'
  refine ⟨hwSub, hadv, fun Φ ε hε hE => ?_⟩
  obtain ⟨S, wS⟩ := hE (dummyAdversary 1 _ _)
    ⟨Adversary.isPPT_dummyAdversary 1 compDummyNetPort, trivial⟩
  exact ConcreteWitness.not_of_lt
    (p := ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
      (Profile.all compDummyNetPort) (fun _ => 5))
    κ (budget κ) ∅ askOnceEnv (fun _ => pure []) ⟨trivial, hcap κ, hrunComp κ⟩
    (by simpa only [hadv S κ] using hε) wS

end RuntimeCompositionSharpness

end Cslib.Crypto.Protocols.UC.Computational
