/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VOPRF
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Security, Consistency, and Guessing Bounds for `fvoprf`

Original library characterizations (no cited theorem) over `Game.SuccWithin` and
`Game.IndistinguishableWithin` for the ideal two-party verifiable oblivious pseudorandom function
functionality `fvoprf gen outBits` (`CslibFrontier/Crypto/Protocols/UC/Functionality/VOPRF.lean`),
in the static-corruption, call-bounded, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`:

1. **Ticket conservation (`fvoprf_ticketConservation_succWithin`):** no `(Z, A)` under any static
   corruption set `C : Finset (Fin 2)` can violate `s.used ≤ s.allowed` in
   `voprfTicketViolationGame` (error `0`), lifted from `fvoprf_ticket_conservation` via
   `Machine.runFrom_comp`.
2. **Honest-table isolation (`fvoprf_honestTable_succWithin`):** when `0 ∉ C`, no adversarial key
   `(some pk, x)` ever enters `table` in `voprfHonestTableViolationGame` (error `0`), lifted from
   `fvoprf_honestTable_invariant` via `Machine.runFrom_comp`.
3. **Key-commitment consistency and non-equivocation (`fvoprf_consistency_succWithin`,
   `fvoprf_noEquivocation_succWithin`):** every ready honest-client output agrees with the unique
   committed key's PRF table (`voprfConsistencyViolationGame`), and in any two-stage execution
   (`voprfEquivocationGame`) a committed key never changes and two delivered outputs for the same
   input never disagree, even when `0 ∈ C` (error `0`), lifted from
   `fvoprf_key_commitment_invariant` via `Machine.runFrom_comp`.
4. **Client-input privacy (`fvoprf_clientPrivacy_indistinguishableWithin`):** for any `C`, `A`
   (even `0 ∈ C`), and `Z`, rewriting client-`1` `.eval x` via `mapVOPRFClientEvalEnv f` leaves
   the execution distribution unchanged (`eval_exec_fvoprf_mapVOPRFClientEvalEnv_eq`), given
   `VOPRFAvoidsPoll` when `1 ∉ C`. The proof reduces to `dummyAdversary` via `exec_eq_exec_dummy`
   and `queriesSatisfy_liftAdversary_runFrom` and commutes unread delivery draws past reads using
   `RandomOracle.answerList_bind_answer` and `RandomOracle.memoize_map_ofList` without `Fintype`.
5. **Fresh-guess bound (`fvoprf_freshGuess_succWithin`):** no `(adv, A)` predicts a fresh
   `(key, y)` absent from `s.table` in `voprfFreshGuessGame` with probability exceeding
   `((2 : ℝ≥0) ^ outBits κ)⁻¹`, attained exactly by `voprfZeroGuessEnv`
   (`succProbability_voprfZeroGuessEnv_fvoprf`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfTicketViolationGame`: concrete UC ticket-conservation game.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestTableViolationGame`: concrete UC honest-table
  isolation game checking `0 ∉ C` directly.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfConsistencyViolationGame`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfEquivocationGame`: key-commitment consistency and two-stage
  adaptive non-equivocation games.
* `Cslib.Crypto.Protocols.UC.VOPRF.mapVOPRFClientEvalInput`,
  `Cslib.Crypto.Protocols.UC.VOPRF.mapVOPRFClientEvalEnv`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFAvoidsPoll`: client-`1` `.eval` rewrite and port predicate.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfFreshGuessGame`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfZeroGuessEnv`: adaptive fresh-guess game and `0`-query
  witness.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.execMachine_fvoprf_ticket_conservation`,
  `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_ticketConservation_succWithin`: lifted ticket invariant
  and unconditional `0`-error concrete ticket conservation.
* `Cslib.Crypto.Protocols.UC.VOPRF.execMachine_fvoprf_honestTable_invariant`,
  `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_honestTable_succWithin`: lifted honest-table invariant
  and unconditional `0`-error honest-table isolation.
* `Cslib.Crypto.Protocols.UC.VOPRF.execMachine_fvoprf_key_commitment_invariant`,
  `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_consistency_succWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_noEquivocation_succWithin`: lifted key-commitment
  invariant, consistency, and two-stage non-equivocation.
* `Cslib.Crypto.Protocols.UC.VOPRF.eval_exec_fvoprf_mapVOPRFClientEvalEnv_eq`,
  `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_clientPrivacy_indistinguishableWithin`: execution
  invariance and unconditional `0`-error client-input privacy.
* `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_freshGuess_succWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfZeroGuessEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_voprfZeroGuessEnv_fvoprf`: fresh-guess upper
  bound and exact `0`-query sharpness witness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities.
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified).
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu, *Highly-Efficient and Composable Password-Protected
  Secret Sharing*][JareckiKiayiasKrawczykXu2016] (locator not verified).
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*][DavidsonFazHernandezSullivanWood2023], IRTF RFC 9497,
  Sections 3.1 and 3.3.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### Shared `execMachine` helpers -/

private theorem mem_support_fvoprf_init {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {s : VOPRFState Param Key} (hs : s ∈ ((fvoprf gen outBits).init κ C).eval.support) :
    ∃ p : Param, s = {
      secParam := κ, param := p, committedKey := none,
      serverCorrupt := decide ((0 : Fin 2) ∈ C),
      clientCorrupt := decide ((1 : Fin 2) ∈ C) } := by
  change s ∈ (ProbComp.eval (gen κ >>= fun p => pure {
    secParam := κ, param := p, committedKey := none,
    serverCorrupt := decide ((0 : Fin 2) ∈ C),
    clientCorrupt := decide ((1 : Fin 2) ∈ C) })).support at hs
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  rcases hs with ⟨p, _, hp⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
  exact ⟨p, hp⟩

private theorem execMachine_fvoprf_secParam {Param Key AdvQ AdvR α : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.secParam = st₀.2.secParam := by
  refine execMachine_invariant_of_mem_support_runFrom (fvoprf gen outBits).toProtocol A κ C
    (fun s₁ s₂ => s₂.secParam = s₁.secParam) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
    (fun q₀ s r hr => ?_) prog st₀ hx
  have hT : ∀ (t : VOPRFState Param Key) k y t', t.secParam = s.secParam →
      (y, t') ∈ (evalTable outBits k t).eval.support → t'.secParam = s.secParam :=
    fun _ _ _ _ h hm => (evalTable_mem_support outBits _ _ hm).elim fun _ he => he ▸ h
  rcases q₀ with ⟨i, inp⟩ | bq
  · have hr' : r ∈ (Machine.closeEval (ProbOracleComp.sample
        (fvoprfOnInput outBits i inp s))).support := hr
    rw [Machine.closeEval_sample] at hr'
    exact fvoprfOnInput_inv outBits (·.secParam = s.secParam) (fun _ h => h) (fun _ h _ => h)
      (fun _ _ h => h) (fun t k y t' h _ hm => hT t k y t' h hm) i inp s rfl hr'
  · have hr' : r ∈ (Machine.closeEval (ProbOracleComp.sample
        (fvoprfOnBackdoor outBits bq s))).support := hr
    rw [Machine.closeEval_sample] at hr'
    exact fvoprfOnBackdoor_inv outBits (·.secParam = s.secParam) (fun _ _ h _ => h)
      (fun t _ _ y t' h _ _ hm => hT { t with pending := none } _ y t' h hm)
      (fun t _ _ y t' h _ _ _ hm =>
        hT { t with pending := none, used := t.used + 1 } _ y t' h hm)
      (fun t _ _ y t' h _ hm => hT t _ y t' h hm) bq s rfl hr'

private theorem execMachine_fvoprf_succWithin_zero {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop)
    (bad : VOPRFState Param Key → Bool) (P : VOPRFState Param Key → Prop)
    (hinit : ∀ κ (s₀ : VOPRFState Param Key),
      s₀ ∈ ((fvoprf gen outBits).init κ C).eval.support → P s₀)
    (hpres : ∀ κ prog (st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State),
      P st₀.2 → ∀ {a : Bool} {st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State},
      (a, st₁) ∈ (Machine.closeEval
        ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support → P st₁.2)
    (hbad : ∀ s, P s → bad s = false) :
    Game.SuccWithin (fun Z κ =>
      let M := execMachine (fvoprf gen outBits).toProtocol A κ C
      (Machine.closeProgram do
        let st₀ ← ProbOracleComp.sample M.init
        let (_, st₁) ← M.runFrom (Z κ z) st₀
        return bad st₁.2).eval) Within (fun _ _ => 0) := by
  intro κ _ Z _
  let M := execMachine (fvoprf gen outBits).toProtocol A κ C
  let g : Game := (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return bad st₁.2).eval
  suffices hfalse : g = PMF.pure false by
    change Game.succProbability g ≤ 0
    simp [hfalse, Game.succProbability]
  rw [← PMF.map_id g, Probability.PMF.map_eq_pure_iff]
  intro b hb
  dsimp only [g] at hb
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  rcases hb with ⟨st₀, hst₀, ⟨_, st₁⟩, hrun, hb'⟩
  rw [id_eq, hb', hbad st₁.2 (hpres κ (Z κ z) st₀
    (hinit κ st₀.2 (mem_support_execMachine_init hst₀).2) hrun)]

/-! ### 1. Unconditional `0`-error ticket conservation (`voprfTicketViolationGame`) -/

/-- Concrete UC ticket-conservation game: wins iff final state satisfies `allowed < used`. -/
@[expose] noncomputable def voprfTicketViolationGame {Param Key AdvQ AdvR : Type}
    (F : IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key))
    (used allowed : F.State → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return decide (allowed st₁.2 < used st₁.2)).eval

/-- `fvoprf_ticket_conservation` lifted along `execMachine (fvoprf gen outBits).toProtocol`. -/
theorem execMachine_fvoprf_ticket_conservation {Param Key AdvQ AdvR α : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} (hs₀ : st₀.2.TicketInv)
    {a : α} {st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.TicketInv := by
  rcases st₀ with ⟨sA₀, sF₀⟩
  rcases (Machine.mem_support_closeEval_map.mp (congrArg Machine.closeEval (Machine.runFrom_comp
    (liftAdversary (A κ C)) (corruptRouter C ((fvoprf gen outBits).toProtocol κ C)) prog sA₀ sF₀) ▸
    (hx : (a, st₁.1, st₁.2) ∈ _))) with ⟨⟨⟨_, _⟩, _⟩, hm, heq⟩
  exact congrArg Prod.snd (Prod.mk.inj heq).2 ▸
    fvoprf_ticket_conservation gen outBits κ C _ sF₀ hs₀ _ _ hm

/-- **Unconditional `0`-error concrete ticket conservation** for `fvoprf gen outBits`. -/
theorem fvoprf_ticketConservation_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (voprfTicketViolationGame (fvoprf gen outBits) VOPRFState.used VOPRFState.allowed A C z)
      Within (fun _ _ => 0) :=
  execMachine_fvoprf_succWithin_zero gen outBits A C z Within
    (fun s => decide (s.allowed < s.used)) VOPRFState.TicketInv
    (fun κ _ h => (fvoprf_init_inv gen outBits κ C h).1)
    (fun κ prog _ hs₀ _ _ hx =>
      execMachine_fvoprf_ticket_conservation gen outBits A κ C prog hs₀ hx)
    (fun _ h => decide_eq_false (Nat.not_lt.mpr h))

/-! ### 2. Honest-table isolation, key-commitment consistency, and non-equivocation -/

/-- Concrete UC honest-table isolation game: wins iff server `0` is honest (`0 ∉ C`) yet a
corrupted-key entry `(some _, _)` appears in `table`. -/
@[expose] noncomputable def voprfHonestTableViolationGame {Param Key AdvQ AdvR : Type}
    (F : IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key))
    (table : F.State → List ((Option Key × List Bool) × ℕ))
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return decide ((0 : Fin 2) ∉ C) && (table st₁.2).any fun ((tag, _), _) => tag.isSome).eval

/-- `fvoprf_honestTable_invariant` lifted along `execMachine (fvoprf gen outBits).toProtocol`. -/
theorem execMachine_fvoprf_honestTable_invariant {Param Key AdvQ AdvR α : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} (hs₀ : st₀.2.HonestTableInv)
    {a : α} {st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.serverCorrupt = st₀.2.serverCorrupt ∧ st₁.2.HonestTableInv := by
  rcases st₀ with ⟨sA₀, sF₀⟩
  rcases (Machine.mem_support_closeEval_map.mp (congrArg Machine.closeEval (Machine.runFrom_comp
    (liftAdversary (A κ C)) (corruptRouter C ((fvoprf gen outBits).toProtocol κ C)) prog sA₀ sF₀) ▸
    (hx : (a, st₁.1, st₁.2) ∈ _))) with ⟨⟨⟨_, _⟩, _⟩, hm, heq⟩
  exact congrArg Prod.snd (Prod.mk.inj heq).2 ▸
    fvoprf_honestTable_invariant gen outBits κ C _ sF₀ hs₀ _ _ hm

/-- **Unconditional `0`-error honest-server table isolation** for `fvoprf gen outBits`. -/
theorem fvoprf_honestTable_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (voprfHonestTableViolationGame (fvoprf gen outBits) VOPRFState.table A C z)
      Within (fun _ _ => 0) :=
  execMachine_fvoprf_succWithin_zero gen outBits A C z Within
    (fun s => decide ((0 : Fin 2) ∉ C) && s.table.any fun ((tag, _), _) => tag.isSome)
    (fun s => s.serverCorrupt = decide ((0 : Fin 2) ∈ C) ∧ s.HonestTableInv)
    (fun κ _ h => ⟨(mem_support_fvoprf_init gen outBits κ C h).elim fun _ he => by simp [he],
      (fvoprf_init_inv gen outBits κ C h).2.1⟩)
    (fun κ prog _ hs₀ _ _ hx =>
      let ⟨hsc, hht⟩ := execMachine_fvoprf_honestTable_invariant gen outBits A κ C prog hs₀.2 hx
      ⟨hsc.trans hs₀.1, hht⟩)
    (fun s ⟨hsc, hht⟩ => by
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp [h0]
      · simp only [h0, not_false_eq_true, decide_true, Bool.true_and, List.any_eq_false]
        exact fun ⟨⟨tag, x⟩, y⟩ hm => by
          simp [hht (hsc.trans (decide_eq_false h0)) tag x y hm])

/-- Concrete UC consistency game: wins iff a ready honest-client output lacks a committed key or
disagrees with the committed key's PRF table lookup. -/
@[expose] noncomputable def voprfConsistencyViolationGame {Param Key AdvQ AdvR : Type}
    [DecidableEq Key]
    (F : IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key))
    (committedKey : F.State → Option Key) (serverCorrupt : F.State → Bool)
    (ready : F.State → Option DeliveredEval)
    (table : F.State → List ((Option Key × List Bool) × ℕ))
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    let bad := match ready st₁.2 with
      | none => false
      | some d =>
        match committedKey st₁.2 with
        | none => true
        | some pk =>
          (table st₁.2).lookup (if serverCorrupt st₁.2 then some pk else none, d.input) !=
            some d.value
    return bad).eval

/-- `fvoprf_key_commitment_invariant` lifted along `execMachine`: preserves `KeyCommitmentInv`,
keeps `committedKey` write-once, and preserves prior table lookups. -/
theorem execMachine_fvoprf_key_commitment_invariant {Param Key AdvQ AdvR α : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} (hs₀ : st₀.2.KeyCommitmentInv)
    {a : α} {st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.KeyCommitmentInv ∧
      (∀ pk, st₀.2.committedKey = some pk → st₁.2.committedKey = some pk) ∧
      (∀ k v, st₀.2.table.lookup k = some v → st₁.2.table.lookup k = some v) := by
  rcases st₀ with ⟨sA₀, sF₀⟩
  rcases (Machine.mem_support_closeEval_map.mp (congrArg Machine.closeEval (Machine.runFrom_comp
    (liftAdversary (A κ C)) (corruptRouter C ((fvoprf gen outBits).toProtocol κ C)) prog sA₀ sF₀) ▸
    (hx : (a, st₁.1, st₁.2) ∈ _))) with ⟨⟨⟨_, _⟩, _⟩, hm, heq⟩
  exact congrArg Prod.snd (Prod.mk.inj heq).2 ▸
    fvoprf_key_commitment_invariant gen outBits κ C _ sF₀ hs₀ _ _ hm

/-- **Unconditional `0`-error evaluation consistency** for `fvoprf gen outBits`. -/
theorem fvoprf_consistency_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (voprfConsistencyViolationGame (fvoprf gen outBits) VOPRFState.committedKey
        VOPRFState.serverCorrupt VOPRFState.ready VOPRFState.table A C z)
      Within (fun _ _ => 0) :=
  execMachine_fvoprf_succWithin_zero gen outBits A C z Within
    (fun s => match s.ready with
      | none => false
      | some d =>
        match s.committedKey with
        | none => true
        | some pk => s.table.lookup (if s.serverCorrupt then some pk else none, d.input) !=
            some d.value)
    VOPRFState.KeyCommitmentInv
    (fun κ _ h => (fvoprf_init_inv gen outBits κ C h).2.2)
    (fun κ prog _ hs₀ _ _ hx =>
      (execMachine_fvoprf_key_commitment_invariant gen outBits A κ C prog hs₀ hx).1)
    (fun s h => by
      cases hr : s.ready with
      | none => rfl
      | some d =>
        obtain ⟨pk, hpk, hlu⟩ := h d hr
        simp [hpk, hlu])

/-- Two-stage adaptive non-equivocation game: wins iff `committedKey` changes after being set or
two delivered honest-client evaluations for the same input disagree. -/
@[expose] noncomputable def voprfEquivocationGame {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (F : IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key))
    (committedKey : F.State → Option Key) (ready : F.State → Option DeliveredEval)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
      (ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) Unit))
    (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (stage2, st₁) ← M.runFrom (adv κ z) st₀
    let (_, st₂) ← M.runFrom stage2 st₁
    let keyChanged := match committedKey st₁.2, committedKey st₂.2 with
      | some pk₁, pk₂ => decide (pk₂ ≠ some pk₁)
      | none, _ => false
    let outputEquiv := match ready st₁.2, ready st₂.2 with
      | some d₁, some d₂ => decide (d₁.input = d₂.input ∧ d₁.value ≠ d₂.value)
      | _, _ => false
    return keyChanged || outputEquiv).eval

/-- **Unconditional `0`-error two-stage non-equivocation** for `fvoprf gen outBits`. -/
theorem fvoprf_noEquivocation_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool →
      ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
        (ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) Unit)) → Prop) :
    Game.SuccWithin
      (voprfEquivocationGame (fvoprf gen outBits) VOPRFState.committedKey VOPRFState.ready A C z)
      Within (fun _ _ => 0) := by
  intro κ _ adv _
  let g := voprfEquivocationGame (fvoprf gen outBits) VOPRFState.committedKey
    VOPRFState.ready A C z adv κ
  suffices hfalse : g = PMF.pure false by
    change Game.succProbability g ≤ 0
    simp [hfalse, Game.succProbability]
  rw [← PMF.map_id g, Probability.PMF.map_eq_pure_iff]
  intro b hb
  dsimp only [g, voprfEquivocationGame] at hb
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  rcases hb with ⟨st₀, hst₀, ⟨stage2, st₁⟩, hrun₁, ⟨_, st₂⟩, hrun₂, hb₃⟩
  have h0 := fvoprf_init_inv gen outBits κ C (mem_support_execMachine_init hst₀).2
  have hkc₁ := (execMachine_fvoprf_key_commitment_invariant gen outBits A κ C (adv κ z)
    h0.2.2 hrun₁).1
  obtain ⟨hkc₂, hpkMono, htabMono⟩ :=
    execMachine_fvoprf_key_commitment_invariant gen outBits A κ C stage2 hkc₁ hrun₂
  have hht₁ := (execMachine_fvoprf_honestTable_invariant gen outBits A κ C (adv κ z)
    h0.2.1 hrun₁).2
  have hscEq := (execMachine_fvoprf_honestTable_invariant gen outBits A κ C stage2 hht₁ hrun₂).1
  have hkey : (match st₁.2.committedKey, st₂.2.committedKey with
      | some pk₁, pk₂ => decide (pk₂ ≠ some pk₁)
      | none, _ => false) = false := by
    cases hpk₁ : st₁.2.committedKey with
    | none => rfl
    | some pk₁ => simp [hpkMono pk₁ hpk₁]
  have hout : (match st₁.2.ready, st₂.2.ready with
      | some d₁, some d₂ => decide (d₁.input = d₂.input ∧ d₁.value ≠ d₂.value)
      | _, _ => false) = false := by
    cases hr₁ : st₁.2.ready with
    | none => rfl
    | some d₁ =>
      cases hr₂ : st₂.2.ready with
      | none => rfl
      | some d₂ =>
        refine decide_eq_false fun ⟨hinp, hne⟩ => hne ?_
        obtain ⟨pk₁, hpk₁, hlu₁⟩ := hkc₁ d₁ hr₁
        obtain ⟨pk₂, hpk₂, hlu₂⟩ := hkc₂ d₂ hr₂
        have hpkEq : pk₂ = pk₁ := Option.some.inj (hpk₂.symm.trans (hpkMono pk₁ hpk₁))
        have hlu₁' := htabMono _ _ hlu₁
        rw [hpkEq, hscEq, ← hinp] at hlu₂
        exact Option.some.inj (hlu₁'.symm.trans hlu₂)
  rw [id_eq, hb₃]
  dsimp only
  rw [hkey, Bool.false_or]
  exact hout

/-! ### 3. Unconditional `0`-error client-input privacy (`mapVOPRFClientEvalEnv`) -/

/-- Rewrites honest client `1`'s `.eval x` inputs via `f`, forwarding all other inputs. -/
@[expose] def mapVOPRFClientEvalInput (f : List Bool → List Bool) : VOPRFInput → VOPRFInput
  | .eval x => .eval (f x)
  | inp => inp

/-- Environment adapter applying `f` to every client (`1`) `.eval` query in `Z`. -/
@[expose] def mapVOPRFClientEvalEnv {Param Key AdvQ AdvR : Type} (f : List Bool → List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) :
    Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        fun
          | .inl (1, inp) => ProbOracleComp.query (Sum.inl (1, mapVOPRFClientEvalInput f inp))
          | q => ProbOracleComp.query q)
      (Z κ z)

/-- Program predicate asserting the environment never calls client `1`'s local `.poll` port. -/
@[expose] def VOPRFAvoidsPoll {Param Key AdvQ AdvR α : Type}
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (fun
      | .inl (i, .poll) => i ≠ 1
      | _ => True)
    prog

section
open ProbOracleComp RandomOracle
open OracleComp (QueriesSatisfy)
variable {Param Key : Type} [DecidableEq Key]

private def mapClientQ {Q R : Type} (f : List Bool → List Bool) : (q : (Fin 2 × VOPRFInput) ⊕ Q) →
    ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) Q R)
      (execSpec 2 VOPRFInput (VOPRFOutput Param Key) Q R q)
  | .inl (1, x) => query (Sum.inl (1, mapVOPRFClientEvalInput f x))
  | q => query q

private noncomputable def memoList {K : Type} [BEq K] (d : PMF ℕ) (ps : List K) :
    List (K × ℕ) → PMF (List (K × ℕ)) :=
  ps.foldr (fun k f l => (memoize (fun _ => d) k l).bind fun p => f p.2) PMF.pure

private theorem memoList_comm {K : Type} [BEq K] [LawfulBEq K] (d : PMF ℕ) (ps : List K) (k : K)
    (l : List (K × ℕ)) (F : ℕ → List (K × ℕ) → PMF Bool)
    (hF : ∀ y a b, ofList a = ofList b → F y a = F y b) :
    (memoList d ps l).bind (fun t => (memoize (fun _ => d) k t).bind fun p => F p.1 p.2) =
      (memoize (fun _ => d) k l).bind fun p => (memoList d ps p.2).bind fun t => F p.1 t := by
  classical
  let G y := Function.extend ofList (F y) (fun _ => PMF.pure false)
  have hG y a : F y a = G y (ofList a) := have h : ∃ b, ofList b = ofList a := ⟨a, rfl⟩
    (hF y a _ h.choose_spec.symm).trans (by simp [G, Function.extend_def, h])
  have hmap qs (a : List (K × ℕ)) : (memoList d qs a).map ofList =
      answerList (fun _ => d) qs (ofList a) := by
    induction qs generalizing a
    · exact PMF.pure_map _ _
    · simp_all [memoList, answerList_cons, ← memoize_map_ofList, pmf_norm, Function.comp_def]
  simpa only [hG, ← hmap, ← memoize_map_ofList, pmf_norm] using
    congrArg (PMF.bind · fun p => G p.1 p.2) (answerList_bind_answer (fun _ => d) ps k (ofList l))

private noncomputable def voprfO (gen : ℕ → ProbComp Param) (ob : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
    (s : VOPRFState Param Key) : PMF (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
      (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
      (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key)) q × VOPRFState Param Key) :=
  Machine.closeEval (((corruptRouter C ((fvoprf gen ob).toProtocol κ C)).handle q).run s)

private theorem runWith_fvoprf_map (gen : ℕ → ProbComp Param) (ob : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (prog) (hp : VOPRFAvoidsPoll (α := Bool) prog)
    {f₁ f₂} {ps₁ ps₂ : List (Option Key × List Bool)} {par ck sc al us p₁ p₂ r₁ r₂ l₁ l₂}
    (hpq : p₁.isSome = p₂.isSome) (hl : ofList l₁ = ofList l₂) :
    (memoList (dyadicSample ob κ).eval ps₁ l₁).bind (fun t => (runWith (voprfO gen ob κ C)
      (simulate (mapClientQ f₁) prog) ⟨κ, par, ck, sc, false, al, us, p₁, r₁, t⟩).map Prod.fst) =
    (memoList (dyadicSample ob κ).eval ps₂ l₂).bind fun t => (runWith (voprfO gen ob κ C)
      (simulate (mapClientQ f₂) prog) ⟨κ, par, ck, sc, false, al, us, p₂, r₂, t⟩).map Prod.fst := by
  set d := (dyadicSample ob κ).eval
  let P := (fvoprf (Param := Param) (Key := Key) gen ob).toProtocol κ C
  set o := voprfO (Key := Key) gen ob κ C
  have hci i x s : o (.inl (i, x)) s = if i ∈ C then PMF.pure (none, s)
      else (fvoprfOnInput ob i x s).eval := (closeEval_corruptRouter_inl C P i x s).trans (by
    split_ifs <;> first | rfl | exact closeEval_toProtocol_inl (fvoprf gen ob) κ C i x s)
  have hcn i x s : o (.inr (.inl (i, x))) s = if i ∈ C then (fvoprfOnInput ob i x s).eval.map
      fun p => (.inl p.1, p.2) else PMF.pure (.inl none, s) := dite (i ∈ C) (fun h =>
    (ite_eq_left h).symm ▸ (closeEval_corruptRouter_inr_inl_mem C P h x s).trans
      (congrArg _ (closeEval_toProtocol_inl (fvoprf gen ob) κ C i x s))) fun h =>
    (ite_eq_right h).symm ▸ closeEval_corruptRouter_inr_inl_notMem C P h x s
  have hcb b s : o (.inr (.inr b)) s = (fvoprfOnBackdoor ob b s).eval.map fun p => (.inr p.1, p.2)
      := (closeEval_corruptRouter_inr_inr C P b s).trans
        (congrArg _ (closeEval_toProtocol_inr (fvoprf gen ob) κ C b s))
  have hev (k : Option Key × List Bool) (p : Param) c s₁ s₂ a u q r l :
      (evalTable ob k ⟨κ, p, c, s₁, s₂, a, u, q, r, l⟩).eval =
      (memoize (fun _ => d) k l).map fun x => (x.1, ⟨κ, p, c, s₁, s₂, a, u, q, r, x.2⟩) := by
    simp [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, d, pmf_norm]
  clear_value o d
  induction prog using induction generalizing f₁ f₂ ps₁ ps₂ par ck sc al us p₁ p₂ r₁ r₂ l₁ l₂ with
  | pure _ => simp [runWith_pure, pmf_norm]
  | sample_bind _ _ ih =>
    simp only [simulate_bind, simulate_sample, runWith_bind, runWith_sample, pmf_norm]
    pmf_swap
    exact ih _ ((QueriesSatisfy.liftBind_iff.mp hp).2 _) hpq hl
  | query_bind q cont ih =>
    obtain ⟨hq, hc⟩ := QueriesSatisfy.liftBind_iff.mp hp
    let go r f u p rd t := (runWith o (simulate (mapClientQ f) (cont r))
      ⟨κ, par, ck, sc, false, al, u, p, rd, t⟩).map Prod.fst
    have hof {r f u p v w a b} (h : ofList a = ofList b) : go r f u p v a = go r f u p w b := by
      simpa [memoList, go] using ih r (hc r) (f₁ := f) (f₂ := f) (ps₁ := []) (ps₂ := [])
        (us := u) (p₁ := p) (p₂ := p) (r₁ := v) (r₂ := w) (l₁ := a) (l₂ := b) rfl h
    have hread k (g : ℕ → _) : (memoList d ps₁ l₁).bind (fun l => (memoize (fun _ => d) k l).bind
        fun p => go (g p.1) f₁ us p₁ r₁ p.2) = (memoList d ps₂ l₂).bind (fun l =>
        (memoize (fun _ => d) k l).bind fun p => go (g p.1) f₂ us p₂ r₂ p.2) := by
      rw [memoList_comm d ps₁ k l₁ _ fun y _ _ => hof (r := g y),
          memoList_comm d ps₂ k l₂ _ fun y _ _ => hof (r := g y)]
      let h₂ := (congrFun hl k).symm
      rcases h₁ : l₁.lookup k with _ | v
      · simpa only [memoize_of_none _ _ _ h₁, memoize_of_none _ _ _ (h₂.trans h₁), pmf_norm] using
          congrArg (PMF.bind d) (funext fun _ => ih _ (hc _) hpq (by simp [ofList_cons, hl]))
      · simpa only [memoize_of_some _ _ _ _ h₁, memoize_of_some _ _ _ _ (h₂.trans h₁), pmf_norm]
          using ih _ (hc _) hpq hl
    have hpush r f ps l u x k := (congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _)
      (funext fun (p : ℕ × _) => hof (r := r) (f := f) (u := u) (p := none) (v := some ⟨x, p.1⟩)
        (w := none) rfl))).trans ((memoList_comm d ps k l _ fun _ _ _ => hof (r := r) (v := none)
      (w := none)).trans (show _ = (memoList d (k :: ps) l).bind _ from (PMF.bind_bind ..).symm))
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | ⟨⟩ | _ | ⟨⟩ | ⟨_, _⟩ <;> (try (fin_cases i <;> cases x)) <;>
      (try exact absurd rfl hq) <;> simp only [Fin.zero_eta, Fin.mk_one, mapClientQ,
        mapVOPRFClientEvalInput, simulate_bind, simulate_query, runWith_bind, runWith_query, hci,
        hcn, hcb, h1, ↓reduceIte, fvoprfOnInput, fvoprfOnBackdoor, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, Bool.false_eq_true, VOPRFState.toStatus, hev, hpq, pmf_norm] <;>
      (try split_ifs <;> try simp only [hev, pmf_norm]) <;> try exact ih _ (hc _) hpq hl
    · exact hread _ (some ∘ .value)
    all_goals try exact hread _ (.inl ∘ some ∘ .value)
    all_goals try exact hread _ (.inr ∘ .evalResult ∘ some)
    all_goals cases p₁ <;> cases p₂ <;> first | exact Bool.noConfusion hpq | (cases ck <;>
      dsimp only <;> simp only [hev, Option.isSome_none, Option.isSome_some, pmf_norm, go, hpush]
      <;> first | (apply ih _ (hc _) (ps₁ := _ :: ps₁) (ps₂ := _ :: ps₂) <;> first | rfl | exact hl)
                | (apply ih _ (hc _) <;> first | rfl | exact hl))

/-- **Exact UC execution invariance under client-`1` input rewriting** (even when `0 ∈ C`; requires
`VOPRFAvoidsPoll (Z κ z)` when `1 ∉ C`, unconditional when `1 ∈ C`). -/
theorem eval_exec_fvoprf_mapVOPRFClientEvalEnv_eq {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (f : List Bool → List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : (1 : Fin 2) ∉ C → VOPRFAvoidsPoll (Z κ z)) :
    (exec (fvoprf gen outBits).toProtocol A C (mapVOPRFClientEvalEnv f Z) κ z).eval =
      (exec (fvoprf gen outBits).toProtocol A C Z κ z).eval := by
  have habs : absorbAdversary C A (mapVOPRFClientEvalEnv f Z) κ z =
      simulate (mapClientQ f) (absorbAdversary C A Z κ z) := by
    simp only [absorbAdversary, Machine.link, show mapVOPRFClientEvalEnv f Z κ z =
      simulate (mapClientQ f) (Z κ z) from (OracleComp.substitute_eq_interpret ..).symm,
      simulate_bind, simulate_sample, simulate_map]
    exact bind_congr fun s => congrArg (Prod.fst <$> ·) <| by
      simpa only [Prod.map_id, id_map, id_eq] using Machine.runFrom_simulate_left
        (liftAdversary (A κ C)) _ id (mapClientQ f) (mapClientQ f) (fun q _ => by
          rcases q with ⟨i, _⟩ | _ <;> try fin_cases i
          all_goals simp [mapClientQ, liftAdversary, Machine.liftRight, StateT.lift, StateT.run,
            Functor.map_map, Machine.liftRightProgram_eq_simulate, simulate_simulate]
          all_goals rfl) _ s
  rw [exec_eq_exec_dummy _ A C, exec_eq_exec_dummy _ A C]
  simp only [exec_dummyAdversary, habs, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_congr_on_support _ _ _ fun s₀ hs₀ => ?_
  simp only [Machine.closeEval_runFrom]
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [simulate, OracleComp.substitute_eq_interpret, runWith_interpret_sumHandler]
    exact congrArg (fun o => (runWith o _ s₀).map Prod.fst) (funext fun
      | .inl (0, _) | .inr _ => funext fun _ => by simp [mapClientQ, runWith_query]
      | .inl (1, _) => funext fun _ => by simp [mapClientQ, runWith_query, h1])
  · obtain ⟨p, hp₀⟩ := mem_support_fvoprf_init gen outBits κ C hs₀
    let s₀' : VOPRFState Param Key := s₀
    change (runWith (voprfO gen outBits κ C) _ s₀').map Prod.fst =
      (runWith (voprfO gen outBits κ C) _ s₀').map Prod.fst
    rw [show s₀' = _ from hp₀, decide_eq_false h1]
    have hid : mapClientQ (Param := Param) (Key := Key) (Q := RoutedNetQ 2 VOPRFInput
        (VOPRFBackQ Key)) (R := RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key)) id =
        query := funext fun | .inl (1, x) => by cases x <;> rfl | .inl (0, _) | .inr _ => rfl
    simpa only [memoList, List.foldr_nil, PMF.pure_bind, hid, simulate_query_self]
      using runWith_fvoprf_map gen outBits κ C h1 (absorbAdversary C A Z κ z)
        (QueriesSatisfy.bind (QueriesSatisfy.sample _) fun sA =>
          (OracleComp.queriesSatisfy_map_iff Prod.fst _).mpr (queriesSatisfy_liftAdversary_runFrom
            (A κ C) (fun ⟨_, x⟩ h => by cases x <;> exact h) (fun _ => trivial) (Z κ z) (hZ h1) sA))
        (f₁ := f) (f₂ := id) (ps₁ := []) (ps₂ := []) rfl rfl
end

/-- **Unconditional `0`-error concrete client-input privacy** for `fvoprf gen outBits`. -/
theorem fvoprf_clientPrivacy_indistinguishableWithin {Param Key AdvQ AdvR : Type}
    {Resource : Type*} [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (f : List Bool → List Bool)
    (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop)
    (hNoPoll : (1 : Fin 2) ∉ C → ∀ κ r Z, Within κ r Z → VOPRFAvoidsPoll (Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fvoprf gen outBits).toProtocol A C (mapVOPRFClientEvalEnv f Z) κ' z).eval)
      (fun Z κ' => (exec (fvoprf gen outBits).toProtocol A C Z κ' z).eval) Within (fun _ _ => 0) :=
  fun κ r Z hW => by
    dsimp only
    rw [eval_exec_fvoprf_mapVOPRFClientEvalEnv_eq gen outBits A C f Z κ z
        (fun h1 => hNoPoll h1 κ r Z hW),
      Game.advantage_self]

/-! ### 4. Unconditional `(2 ^ outBits κ)⁻¹` fresh-guess bound and `0`-query sharpness witness -/

/-- Adaptive fresh-guess game: runs `adv κ z` to output `(key, y)` and wins iff `key` is absent from
`st₁.2.table` and `evalTable outBits key st₁.2` returns `y`. -/
@[expose] noncomputable def voprfFreshGuessGame {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
      ((Option Key × List Bool) × ℕ))
    (κ : ℕ) : Game :=
  let M := execMachine (fvoprf gen outBits).toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let ((key, y), st₁) ← M.runFrom (adv κ z) st₀
    match st₁.2.table.lookup key with
    | some _ => return false
    | none =>
      let (v, _) ← ProbOracleComp.sample (evalTable outBits key st₁.2)
      return decide (v = y)).eval

/-- **Unconditional fresh-guess bound** `((2 : ℝ≥0) ^ outBits κ)⁻¹` for `fvoprf gen outBits`. -/
theorem fvoprf_freshGuess_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool →
      ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
        ((Option Key × List Bool) × ℕ)) → Prop) :
    Game.SuccWithin (voprfFreshGuessGame gen outBits A C z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ outBits κ)⁻¹) := by
  intro κ _ adv _
  let M := execMachine (fvoprf gen outBits).toProtocol A κ C
  let stage1 := Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    M.runFrom (adv κ z) st₀
  let stage2 : (((Option Key × List Bool) × ℕ) × M.State) → Game := fun ((key, y), (_, sF)) =>
    match sF.table.lookup key with
    | some _ => PMF.pure false
    | none => ProbComp.eval ((evalTable outBits key sF).bind fun r => pure (decide (r.1 = y)))
  have hgame : voprfFreshGuessGame gen outBits A C z adv κ = stage1.eval.bind stage2 := by
    dsimp only [voprfFreshGuessGame, stage1]
    simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun st₀ =>
      congrArg (PMF.bind _) (funext fun ⟨⟨key, y⟩, ⟨_, sF⟩⟩ => ?_))
    cases hlu : sF.table.lookup key
    · simp [stage2, hlu, PFunctor.FreeM.bind_eq_bind]
    · simp [stage2, hlu, ProbComp.eval_pure, Machine.closeProgram_pure]
  rw [hgame]
  refine Game.succProbability_bind_le_of_support stage1.eval stage2 fun ⟨⟨key, y⟩, ⟨_, sF⟩⟩ hx => ?_
  simp only [stage1, Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hx
  rcases hx with ⟨st₀, hst₀, hx'⟩
  obtain ⟨_, hp₀⟩ := mem_support_fvoprf_init gen outBits κ C (mem_support_execMachine_init hst₀).2
  have hsec₁ : sF.secParam = κ :=
    (execMachine_fvoprf_secParam gen outBits A κ C (adv κ z) hx').trans (by simp [hp₀])
  dsimp only [stage2]
  cases hmiss : sF.table.lookup key with
  | some _ => simp [Game.succProbability]
  | none =>
    simp only [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, hsec₁,
      memoize_of_none _ _ _ hmiss, bind_assoc, pure_bind, PFunctor.FreeM.bind_eq_bind,
      Game.succProbability, pmf_norm]
    rw [Probability.PMF.bind_pure_decide_eq_apply_true', ← ENNReal.coe_le_coe]
    refine ENNReal.coe_toNNReal_le_self.trans ((eval_dyadicSample_le outBits κ y).trans_eq ?_)
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Constant zero-guess environment (`0` queries) guessing `(key₀, 0)`. -/
@[expose] def voprfZeroGuessEnv {Param Key AdvQ AdvR : Type} (key₀ : Option Key × List Bool) :
    ℕ → List Bool → ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
      ((Option Key × List Bool) × ℕ) :=
  fun _ _ => pure (key₀, 0)

/-- `voprfZeroGuessEnv` uses `0` oracle queries. -/
theorem voprfZeroGuessEnv_isQueryBounded {Param Key AdvQ AdvR : Type}
    (key₀ : Option Key × List Bool) (κ : ℕ) (z : List Bool) :
    (voprfZeroGuessEnv (Param := Param) (AdvQ := AdvQ) (AdvR := AdvR) key₀ κ z).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `voprfZeroGuessEnv` attains `((2 : ℝ≥0) ^ outBits κ)⁻¹` exactly in `voprfFreshGuessGame`. -/
theorem succProbability_voprfZeroGuessEnv_fvoprf {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (key₀ : Option Key × List Bool) (κ : ℕ) :
    Game.succProbability
      (voprfFreshGuessGame gen outBits A C z (voprfZeroGuessEnv key₀) κ) =
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  have hgame : voprfFreshGuessGame gen outBits A C z (voprfZeroGuessEnv key₀) κ =
        ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) := by
    dsimp only [voprfFreshGuessGame, voprfZeroGuessEnv]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => ?_).trans (PMF.bind_const _ _)
    obtain ⟨_, hp₀⟩ := mem_support_fvoprf_init gen outBits κ C (mem_support_execMachine_init hst₀).2
    have hsec0 : st₀.2.secParam = κ := by simp [hp₀]
    have htab0 : st₀.2.table = [] := by simp [hp₀]
    simp only [Machine.runFrom_pure, pure_bind, htab0, List.lookup_nil, evalTable,
      evalRandomOracleOn, evalRandomOracle, StateT.run, hsec0, memoize_nil, bind_assoc,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
      ProbComp.eval_bind, PFunctor.FreeM.bind_eq_bind]
  rw [hgame, Game.succProbability]
  have happly : ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) true =
      (dyadicSample outBits κ).eval 0 := by
    rw [PFunctor.FreeM.bind_eq_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    exact Probability.PMF.bind_pure_decide_eq_apply_true' _ 0
  have hle := eval_dyadicSample_apply outBits κ 0
  simp only [Nat.two_pow_pos (outBits κ), ↓reduceIte] at hle
  rw [happly, hle, ← ENNReal.coe_ofNat, ← ENNReal.coe_pow,
    ← ENNReal.coe_inv (by positivity), ENNReal.toNNReal_coe]

end Cslib.Crypto.Protocols.UC.VOPRF
