/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PKE
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTableConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Zero-Error Security and Decryption Correctness for `fpke`

This module provides **original library characterizations** (no cited theorem) over
`Game.IndistinguishableWithin` and `Game.SuccWithin` for the ideal two-party public-key encryption
functionality `fpke validMsg dummy`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/PKE.lean`), in the **statistical,
unbounded-local-computation, call-bounded, static-corruption, pull-based UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; oracle and coin call counts only, leaving
running time out of scope, `#6043`, `#11047`):

* **Plaintext hiding with an honest decryptor (`exec_fpkeChallenge_eq`,
  `fpkeChallenge_indistinguishableWithin`):** `fpkeChallenge validMsg dummy b` wraps `fpke` with a
  left-or-right `.encryptPair pk m₀ m₁` input (admitting requests when `s.pk == some pk`,
  `validMsg s.secParam m₀ = true`, `validMsg s.secParam m₁ = true`, and
  `dummy s.secParam m₀ = dummy s.secParam m₁`) and masks `.decryptTable c` poll outputs through
  `dummy`. Whenever decryptor `0` is honest (`0 ∉ C`, allowing `1 ∈ C`), both challenge worlds have
  identical execution distributions and `Game.IndistinguishableWithin` error `0` over arbitrary
  `{Resource : Type*}` and `Within`.
* **First-write-wins table immutability (`execMachine_fpke_mem_support_table_lookup`):** recorded
  entries `table.lookup c = some m` are preserved across `fpke` execution steps for any static
  corruption set `C`.
* **Decryption correctness with both parties honest (`fpke_decCorrect_succWithin`):** in the
  decryption experiment `pkeDecCorrectGame`, which fixes `C = ∅` and lets the adversary
  `PKECorrectAdv` act only on the adversary port `netSpec AdvQ AdvR`, encrypting an
  adversary-chosen valid plaintext `m` under the generated `pk` and decrypting the delivered
  ciphertext `c` never returns `.plaintext m?` with `m? ≠ some m` (`0`-error `Game.SuccWithin` over
  arbitrary `{Resource : Type*}` and `Within`). The experiment's parties issue the only party
  inputs, so `table` holds no earlier entry for `c` when the encryption is delivered. A corrupted
  party would make the experiment's own honest-port queries return `none` for every protocol, so
  `C ≠ ∅` is excluded rather than covered vacuously.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PKEChallengeInput`,
  `Cslib.Crypto.Protocols.UC.PKEState.challengeInput`, `Cslib.Crypto.Protocols.UC.fpkeChallenge`:
  left-or-right challenge wrapper around `fpke`.
* `Cslib.Crypto.Protocols.UC.PKECorrectAdv`, `Cslib.Crypto.Protocols.UC.pkeDecCorrectProgram`,
  `Cslib.Crypto.Protocols.UC.pkeDecCorrectGame`: adaptive UC PKE decryption-correctness game at
  `C = ∅`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fpkeChallenge_eq`,
  `Cslib.Crypto.Protocols.UC.fpkeChallenge_indistinguishableWithin`: zero-error plaintext hiding
  of `fpkeChallenge` whenever `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.execMachine_fpke_mem_support_table_lookup`: first-write-wins table
  preservation of `fpke` for any static corruption set `C`.
* `Cslib.Crypto.Protocols.UC.fpke_decCorrect_succWithin`: zero-error decryption correctness of
  `fpke` at `C = ∅`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*, J. Cryptol.
  24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14): background for `fpke`; all
  concrete bounds here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Left-or-right challenge view (`fpkeChallenge`) -/

/-- Party inputs of `fpkeChallenge`: mirrors `PKEInput`, adding `encryptPair pk m₀ m₁` so
encryptor `1` can submit challenge pairs alongside regular `encrypt` requests. -/
inductive PKEChallengeInput : Type
  /-- Decryptor `0` requests key generation. -/
  | keyGen
  /-- Encryptor `1` requests a non-challenge encryption under `pk`. -/
  | encrypt (pk m : List Bool)
  /-- Encryptor `1` offers challenge plaintexts `m₀` (`false`) and `m₁` (`true`) under `pk`. -/
  | encryptPair (pk m₀ m₁ : List Bool)
  /-- Decryptor `0` requests decryption of ciphertext `c`. -/
  | decrypt (c : List Bool)
  /-- Party `0` or `1` polls its ready output slot. -/
  | poll
  deriving DecidableEq, Repr

/-- Party-port transition of `fpkeChallenge validMsg dummy b`, built from `PKEState.input`:
`encryptPair pk m₀ m₁` is forwarded as `PKEInput.encrypt pk` of the message selected by `b` when
`s.pk == some pk`, both messages satisfy `validMsg`, and they share the same `dummy` image (any
other pair is ignored); on party `0`'s `poll`, `.decryptTable c` plaintexts are masked via `dummy`
so honest decryption does not expose the challenge bit directly. -/
@[expose] def PKEState.challengeInput (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool) (i : Fin 2) (x : PKEChallengeInput)
    (s : PKEState) : Option PKEOutput × PKEState :=
  match x with
  | .keyGen => s.input validMsg i .keyGen
  | .encrypt pk m => s.input validMsg i (.encrypt pk m)
  | .decrypt c => s.input validMsg i (.decrypt c)
  | .encryptPair pk m₀ m₁ =>
    if s.pk == some pk && validMsg s.secParam m₀ && validMsg s.secParam m₁ &&
        dummy s.secParam m₀ == dummy s.secParam m₁ then
      s.input validMsg i (.encrypt pk (if b then m₁ else m₀))
    else (none, s)
  | .poll =>
    match i, s.ready0 with
    | 0, some (.decryptTable c) =>
      (some (.plaintext ((s.table.lookup c).map (dummy s.secParam))), s)
    | _, _ => s.input validMsg i .poll

/-- Left-or-right challenge functionality around `fpke validMsg dummy` with bit `b`: the state,
initial state and backdoor are those of `fpke`, and party inputs go through
`PKEState.challengeInput`. -/
@[expose] def fpkeChallenge (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (b : Bool) : IdealFunctionality 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init := (fpke validMsg dummy).init
  onInput i x s := pure (PKEState.challengeInput validMsg dummy b i x s)
  onBackdoor := (fpke validMsg dummy).onBackdoor

/-- States of the two worlds of `fpkeChallenge` with an honest decryptor: equal up to the pending
and recorded plaintexts, which agree under `dummy`. -/
private def PKEChallengeRel (dummy : ℕ → List Bool → List Bool) (s₀ s₁ : PKEState) : Prop :=
  s₀.secParam = s₁.secParam ∧ s₀.decryptorCorrupt = false ∧ s₁.decryptorCorrupt = false ∧
    s₀.pk = s₁.pk ∧ s₀.pending0 = s₁.pending0 ∧ s₀.ready0 = s₁.ready0 ∧ s₀.ready1 = s₁.ready1 ∧
    (match s₀.pending1, s₁.pending1 with
      | none, none => True
      | some (pk₀, m₀), some (pk₁, m₁) =>
        pk₀ = pk₁ ∧ (m₀ = m₁ ∨ (s₀.pk = some pk₀ ∧ dummy s₀.secParam m₀ = dummy s₀.secParam m₁))
      | _, _ => False) ∧
    ∀ c, (s₀.table.lookup c).map (dummy s₀.secParam) = (s₁.table.lookup c).map (dummy s₀.secParam)

private theorem PKEChallengeRel.input (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (i : Fin 2) (x : PKEChallengeInput) {s₀ s₁ : PKEState}
    (h : PKEChallengeRel dummy s₀ s₁) :
    (s₀.challengeInput validMsg dummy false i x).1 =
        (s₁.challengeInput validMsg dummy true i x).1 ∧
      PKEChallengeRel dummy (s₀.challengeInput validMsg dummy false i x).2
        (s₁.challengeInput validMsg dummy true i x).2 := by
  obtain ⟨κ, _, pk, p0, r0, p1₀, r1, t₀⟩ := s₀
  obtain ⟨_, _, _, _, _, p1₁, _, t₁⟩ := s₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩ := h
  rcases p1₀ with _ | ⟨pkₐ, a⟩ <;> rcases p1₁ with _ | ⟨pk_b, b⟩ <;> try exact hp1.elim
  all_goals
    try obtain ⟨rfl, hp1⟩ : _ ∧ _ := hp1
    by_cases hi : i = 0 <;> cases x <;> rcases r0 with _ | (_ | c | _) <;>
      simp only [PKEState.challengeInput, PKEState.input, hi, ↓reduceIte] <;> (try split_ifs) <;>
      simp_all [PKEChallengeRel]

private theorem PKEChallengeRel.backdoor (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ)
    {s₀ s₁ : PKEState} (h : PKEChallengeRel dummy s₀ s₁) :
    (s₀.backdoor dummy q).1 = (s₁.backdoor dummy q).1 ∧
      PKEChallengeRel dummy (s₀.backdoor dummy q).2 (s₁.backdoor dummy q).2 := by
  obtain ⟨κ, _, pk, p0, r0, p1₀, r1, t₀⟩ := s₀
  obtain ⟨_, _, _, _, _, p1₁, _, t₁⟩ := s₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hp1, htbl⟩ := h
  have hsome : ∀ c, (t₀.lookup c).isSome = (t₁.lookup c).isSome := fun c => by
    simpa using congrArg Option.isSome (htbl c)
  have hins : ∀ a b : List Bool, dummy κ a = dummy κ b → ∀ c c',
      ((insertTableIfAbsent t₀ c a).lookup c').map (dummy κ) =
        ((insertTableIfAbsent t₁ c b).lookup c').map (dummy κ) := fun a b hab c c' => by
    rw [lookup_insertTableIfAbsent, lookup_insertTableIfAbsent, hsome c]
    split_ifs <;> simp [htbl c', hab]
  rcases p1₀ with _ | ⟨pkₐ, a⟩ <;> rcases p1₁ with _ | ⟨pk_b, b⟩ <;> try exact hp1.elim
  · cases q <;> rcases p0 with _ | (_ | c) <;> simp only [PKEState.backdoor, hsome] <;>
      (try split_ifs) <;> simp_all [PKEChallengeRel]
  · obtain ⟨rfl, hp1⟩ : _ ∧ _ := hp1
    have hd : dummy κ a = dummy κ b := hp1.elim (congrArg _) And.right
    cases q <;> rcases p0 with _ | (_ | c) <;> simp only [PKEState.backdoor, hsome] <;>
      (try split_ifs) <;> simp_all [PKEChallengeRel, hins a b hd]

/-- **Plaintext hiding with an honest decryptor.** Whenever decryptor `0` is honest (`0 ∉ C`,
permitting `1 ∈ C`), every adversary `A` and environment `Z` induce identical execution
distributions against `fpkeChallenge validMsg dummy false` and `fpkeChallenge validMsg dummy true`.
-/
theorem exec_fpkeChallenge_eq (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEChallengeInput PKEOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fpkeChallenge validMsg dummy false).toProtocol A C Z κ z =
      exec (fpkeChallenge validMsg dummy true).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fpkeChallenge validMsg dummy false).toProtocol,
    exec_eq_exec_dummy (fpkeChallenge validMsg dummy true).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fpkeChallenge, fpke,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind, decide_eq_false h0]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fpkeChallenge validMsg dummy false).toProtocol κ C))
    (corruptRouter C ((fpkeChallenge validMsg dummy true).toProtocol κ C))
    (fun _ => True) (PKEChallengeRel dummy) (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, fun _ => rfl⟩ _ _ (fun _ _ _ _ => rfl)
    fun q s₀ s₁ k₀ k₁ _ hrel hk => ?_
  have step : ∀ (m₀ : ProbOracleComp OracleSpec.empty _) (m₁ : ProbOracleComp OracleSpec.empty _)
      (p₀ p₁ : _ × PKEState), m₀ = pure p₀ → m₁ = pure p₁ →
      p₀.1 = p₁.1 ∧ PKEChallengeRel dummy p₀.2 p₁.2 → (m₀ >>= k₀) = (m₁ >>= k₁) := by
    rintro _ _ ⟨r, a⟩ ⟨_, b⟩ rfl rfl ⟨rfl, hab⟩
    exact (pure_bind _ _).trans ((hk r a b hab).trans (pure_bind _ _).symm)
  have hl := fun b => (fpkeChallenge validMsg dummy b).corruptRouter_handle_inl_run_pure κ C
    (onIn := PKEState.challengeInput validMsg dummy b) fun _ _ _ => rfl
  have hr (b : Bool) (q : RoutedNetQ 2 PKEChallengeInput PKEBackQ) (s : PKEState) :
      ((corruptRouter C ((fpkeChallenge validMsg dummy b).toProtocol κ C)).handle (.inr q)).run s =
        pure (routedPure C (PKEState.challengeInput validMsg dummy b) (PKEState.backdoor dummy)
          q s) :=
    (fpkeChallenge validMsg dummy b).corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl)
      (fun _ _ => rfl) q s
  have hin := fun i x => hrel.input validMsg dummy i x
  dsimp only [corruptRouter, IdealFunctionality.toProtocol, fpkeChallenge] at s₀ s₁
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · refine step _ _ _ _ (hl false i x s₀) (hl true i x s₁) ?_
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    exacts [⟨trivial, hrel⟩, hin i x]
  · refine step _ _ _ _ (hr false (.inl (i, x)) s₀) (hr true (.inl (i, x)) s₁) ?_
    by_cases hi : i ∈ C <;> simp only [routedPure_inl, hi, ↓reduceIte]
    exacts [⟨congrArg Sum.inl (hin i x).1, (hin i x).2⟩, ⟨trivial, hrel⟩]
  · exact step _ _ _ _ (hr false (.inr q) s₀) (hr true (.inr q) s₁)
      ⟨congrArg Sum.inr (hrel.backdoor dummy q).1, (hrel.backdoor dummy q).2⟩

/-- **Concrete `0`-error plaintext hiding for `fpkeChallenge`.** Whenever decryptor `0 ∉ C`, the
two worlds of `fpkeChallenge validMsg dummy` are `Game.IndistinguishableWithin` with error `0`
over arbitrary `{Resource : Type*}` and `Within`. -/
theorem fpkeChallenge_indistinguishableWithin {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Within : ℕ → Resource → Environment 2 PKEChallengeInput PKEOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fpkeChallenge validMsg dummy false).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fpkeChallenge validMsg dummy true).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fpkeChallenge_eq validMsg dummy A h0 Z κ z, Game.advantage_self]

/-! ### Table immutability for `fpke` -/

private theorem PKEState.table_input (validMsg : ℕ → List Bool → Bool) (i : Fin 2) (x : PKEInput)
    (s : PKEState) : (s.input validMsg i x).2.table = s.table := by
  by_cases hi : i = 0 <;> cases x <;> simp only [PKEState.input, hi, ↓reduceIte] <;>
    (try split_ifs) <;> try rfl
  rcases s.ready0 with _ | (_ | _ | _) <;> rfl

private theorem PKEState.firstWriteRel_backdoor (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ)
    (s : PKEState) : FirstWriteRel s.table (s.backdoor dummy q).2.table := by
  cases q <;> simp only [PKEState.backdoor] <;> split <;> (try split_ifs) <;>
    first | exact FirstWriteRel.refl _ | exact FirstWriteRel.insertTableIfAbsent _ _ _

/-- **First-write-wins table preservation for `fpke`.** Across any execution of `execMachine`
for `fpke validMsg dummy` and any static corruption set `C`, a recorded entry
`table.lookup c = some m` remains `some m` on every reachable state. -/
theorem execMachine_fpke_mem_support_table_lookup (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (c m : List Bool)
    (prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput AdvQ AdvR) α)
    (st₀ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State)
    (htbl : st₀.2.table.lookup c = some m)
    {a : α} {st₁ : (execMachine (fpke validMsg dummy).toProtocol A κ C).State}
    (hx : (a, st₁) ∈
      (Machine.closeEval ((execMachine (fpke validMsg dummy).toProtocol A κ C).runFrom
        prog st₀)).support) :
    st₁.2.table.lookup c = some m := by
  refine execMachine_firstWriteRel_of_handle (fpke validMsg dummy).toProtocol A κ C
    PKEState.table (fun q₀ s₀ r hr => ?_) prog st₀ hx c m htbl
  rcases q₀ with ⟨i, x⟩ | q <;>
    uc_norm [IdealFunctionality.toProtocol, fpke, StateT.run] at hr <;>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
  · exact (PKEState.table_input validMsg i x s₀).symm ▸ FirstWriteRel.refl _
  · exact PKEState.firstWriteRel_backdoor dummy q s₀

/-! ### Decryption correctness for `fpke` with both parties honest -/

/-- Multi-stage adversary for the UC PKE decryption-correctness experiment, interacting solely on
the adversary/network port `netSpec AdvQ AdvR`. -/
structure PKECorrectAdv (AdvQ AdvR : Type) : Type where
  /-- Stage 1: deliver or interact after decryptor `0` calls `.keyGen`. -/
  deliverKeyGen : ℕ → List Bool → ProbOracleComp (netSpec AdvQ AdvR) Unit
  /-- Stage 2: adaptively select plaintext `m` given generated public key `pk`. -/
  chooseMsg : ℕ → List Bool → List Bool → ProbOracleComp (netSpec AdvQ AdvR) (List Bool)
  /-- Stage 3: deliver encryption after encryptor `1` submits `.encrypt pk m`. -/
  deliverEncrypt : ℕ → List Bool → ProbOracleComp (netSpec AdvQ AdvR) Unit
  /-- Stage 4: deliver decryption after decryptor `0` submits `.decrypt c`. -/
  deliverDecrypt : ℕ → List Bool → List Bool → ProbOracleComp (netSpec AdvQ AdvR) Unit

/-- UC PKE decryption-correctness experiment: generates `pk`, has `adv` select a plaintext `m`
(returning `false` unless `validMsg κ m`), encrypts `m` under `pk` to obtain `c`, decrypts `c` at
party `0`, and returns `true` iff party `0` outputs `.plaintext m?` with `m? ≠ some m`. The
adversary stages of `adv` talk only to the adversary port `netSpec AdvQ AdvR`, so the experiment's
own `queryParty` calls are the only party inputs when no party is corrupted. -/
@[expose] def pkeDecCorrectProgram {AdvQ AdvR : Type}
    (validMsg : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool)
    (adv : PKECorrectAdv AdvQ AdvR) :
    ProbOracleComp (execSpec 2 PKEInput PKEOutput AdvQ AdvR) Bool := do
  let _ ← queryParty 0 .keyGen
  liftNet (adv.deliverKeyGen κ z)
  let pkOut ← queryParty 0 .poll
  match pkOut with
  | some (.publicKey pk) =>
    let m ← liftNet (adv.chooseMsg κ z pk)
    if !validMsg κ m then return false
    let _ ← queryParty 1 (.encrypt pk m)
    liftNet (adv.deliverEncrypt κ z)
    let ctOut ← queryParty 1 .poll
    match ctOut with
    | some (.ciphertext c) =>
      let _ ← queryParty 0 (.decrypt c)
      liftNet (adv.deliverDecrypt κ z c)
      let decOut ← queryParty 0 .poll
      match decOut with
      | some (.plaintext m?) => return decide (m? ≠ some m)
      | _ => return false
    | _ => return false
  | _ => return false

/-- Evaluated UC PKE decryption-correctness game for any PKE-interface protocol `π`, with both
parties honest (`C = ∅`): a corrupted party would make the experiment's honest-port queries return
`none`, and hence the game `PMF.pure false`, for every `π`. -/
@[expose] noncomputable def pkeDecCorrectGame {NetQ NetR AdvQ AdvR : Type}
    (π : Protocol 2 PKEInput PKEOutput NetQ NetR) (validMsg : ℕ → List Bool → Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput NetQ NetR AdvQ AdvR)
    (z : List Bool) (adv : PKECorrectAdv AdvQ AdvR) (κ : ℕ) : Game :=
  (exec π A ∅ (fun κ z => pkeDecCorrectProgram validMsg κ z adv) κ z).eval

/-- Honest party inputs at `C = ∅` run `PKEState.input` on the functionality state. -/
private theorem mem_support_runFrom_queryParty_fpke {AdvQ AdvR : Type}
    {validMsg : ℕ → List Bool → Bool} {dummy : ℕ → List Bool → List Bool}
    {A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR} {κ : ℕ} {i : Fin 2}
    {x : PKEInput} {st₀ st₁ : (execMachine (fpke validMsg dummy).toProtocol A κ ∅).State}
    {out : Option PKEOutput}
    (h : (out, st₁) ∈ (Machine.closeEval ((execMachine (fpke validMsg dummy).toProtocol A κ
      ∅).runFrom (queryParty i x) st₀)).support) :
    out = (PKEState.input validMsg i x st₀.2).1 ∧
      st₁.2 = (PKEState.input validMsg i x st₀.2).2 := by
  have heq : Machine.closeEval ((execMachine (fpke validMsg dummy).toProtocol A κ ∅).runFrom
      (queryParty i x) st₀) =
      (PMF.pure ((PKEState.input validMsg i x st₀.2).1,
          (st₀.1, (PKEState.input validMsg i x st₀.2).2)) :
        PMF (Option PKEOutput × (execMachine (fpke validMsg dummy).toProtocol A κ ∅).State)) := by
    uc_norm [queryParty]
  rw [heq, PMF.mem_support_pure_iff] at h
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.2) h⟩

/-- A state predicate closed under `PKEState.backdoor` is preserved by every adversary stage at
`C = ∅`: the adversary reaches `fpke` only through its backdoor. -/
private theorem fpke_liftNet_invariant {AdvQ AdvR α : Type}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR) (κ : ℕ)
    (Q : PKEState → Prop) (hBack : ∀ q s, Q s → Q (PKEState.backdoor dummy q s).2)
    (p : ProbOracleComp (netSpec AdvQ AdvR) α)
    {st₀ : (execMachine (fpke validMsg dummy).toProtocol A κ ∅).State} (hs : Q st₀.2)
    {x : α × (execMachine (fpke validMsg dummy).toProtocol A κ ∅).State}
    (hx : x ∈ (Machine.closeEval
      ((execMachine (fpke validMsg dummy).toProtocol A κ ∅).runFrom (liftNet p) st₀)).support) :
    Q x.2.2 := by
  rw [closeEval_runFrom_liftNet] at hx
  refine ProbOracleComp.runWith_invariant _ (fun st => Q st.2) (fun a st hst r st' hr => ?_)
    p st₀ hs x.1 x.2 hx
  rw [execMachine_handle_inr (fpke validMsg dummy).toProtocol A κ ∅ a st] at hr
  uc_norm at hr
  supp_cases hr with ⟨⟨⟨_, _⟩, sF'⟩, hz, heq⟩
  obtain ⟨_, rfl⟩ := Prod.mk.inj heq
  rw [closeEval_runFrom_liftNet] at hz
  refine ProbOracleComp.runWith_invariant _ Q (fun q s hq b s' hb => ?_) _ st.2 hst _ sF' hz
  rw [(fpke validMsg dummy).corruptRouter_handle_inr_run_pure κ ∅
    (onIn := PKEState.input validMsg) (onBack := PKEState.backdoor dummy) (fun _ _ _ => rfl)
    (fun _ _ => rfl) q s] at hb
  uc_norm at hb
  rw [show s' = _ from congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hb)]
  rcases q with ⟨i, y⟩ | bq
  · exact (congrArg (fun p => Q p.2) (routedPure_inl_of_notMem (PKEState.input validMsg)
      (PKEState.backdoor dummy) (Finset.notMem_empty i) y s)).mpr hq
  · exact hBack bq s hq

/-- State of `fpke` at `C = ∅` once key generation has delivered `pk` and nothing is pending. -/
private def PKEState.keyed (κ : ℕ) (pk : List Bool) : PKEState :=
  { secParam := κ, decryptorCorrupt := false, pk := some pk, ready0 := some (.publicKey pk) }

/-- States of the key-generation stage of `pkeDecCorrectProgram`. -/
private def PKEKeyInv (κ : ℕ) (s : PKEState) : Prop :=
  s = { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen } ∨
    ∃ pk, s = .keyed κ pk

/-- States of the encryption stage of `pkeDecCorrectProgram` for plaintext `m` under `pk`. -/
private def PKEEncInv (κ : ℕ) (pk m : List Bool) (s : PKEState) : Prop :=
  s = { PKEState.keyed κ pk with pending1 := some (pk, m) } ∨
    ∃ c, s = { PKEState.keyed κ pk with ready1 := some (.ciphertext c), table := [(c, m)] }

/-- States of the decryption stage of `pkeDecCorrectProgram` for the recorded pair `(c, m)`. -/
private def PKEDecInv (κ : ℕ) (pk m c : List Bool) (s : PKEState) : Prop :=
  s = { PKEState.keyed κ pk with
      ready1 := some (.ciphertext c), table := [(c, m)], pending0 := some (.decrypt c) } ∨
    s = { PKEState.keyed κ pk with
      ready1 := some (.ciphertext c), table := [(c, m)], ready0 := some (.decryptTable c) }

private theorem PKEKeyInv.backdoor (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ) {κ : ℕ}
    {s : PKEState} (h : PKEKeyInv κ s) : PKEKeyInv κ (s.backdoor dummy q).2 := by
  rcases h with rfl | ⟨pk, rfl⟩ <;> cases q <;>
    simp [PKEKeyInv, PKEState.backdoor, PKEState.keyed]

private theorem PKEState.backdoor_keyed (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ)
    (κ : ℕ) (pk : List Bool) : ((PKEState.keyed κ pk).backdoor dummy q).2 = .keyed κ pk := by
  cases q <;> simp [PKEState.backdoor, PKEState.keyed]

private theorem PKEEncInv.backdoor (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ) {κ : ℕ}
    {pk m : List Bool} {s : PKEState} (h : PKEEncInv κ pk m s) :
    PKEEncInv κ pk m (s.backdoor dummy q).2 := by
  rcases h with rfl | ⟨c, rfl⟩ <;> cases q <;>
    simp [PKEEncInv, PKEState.backdoor, PKEState.keyed, insertTableIfAbsent]

private theorem PKEDecInv.backdoor (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ) {κ : ℕ}
    {pk m c : List Bool} {s : PKEState} (h : PKEDecInv κ pk m c s) :
    PKEDecInv κ pk m c (s.backdoor dummy q).2 := by
  rcases h with rfl | rfl <;> cases q <;> simp [PKEDecInv, PKEState.backdoor, PKEState.keyed]

/-- **Concrete `0`-error decryption correctness for `fpke`.** With both parties honest (`C = ∅`),
for every adversary `A`, every `PKECorrectAdv` (which acts only on the adversary port
`netSpec AdvQ AdvR`), and arbitrary `{Resource : Type*}` and `Within`, `pkeDecCorrectGame` against
`fpke validMsg dummy` has violation probability `0`. -/
theorem fpke_decCorrect_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR) (z : List Bool)
    (Within : ℕ → Resource → PKECorrectAdv AdvQ AdvR → Prop) :
    Game.SuccWithin (pkeDecCorrectGame (fpke validMsg dummy).toProtocol validMsg A z) Within
      (fun _ _ => 0) := by
  intro κ _ adv _
  refine (Game.succProbability_eq_zero_of_support fun b hmem => ?_).le
  change b ∈ (Machine.closeEval ((execMachine _ A κ ∅).link _)).support at hmem
  supp_cases hmem [Machine.link, Machine.closeEval_bind, Machine.closeEval_map,
    Machine.closeEval_sample] with ⟨st₀, hst₀, ⟨b', stFin⟩, hprog, rfl⟩
  have hP0 := (mem_support_execMachine_init hst₀).2
  uc_norm [IdealFunctionality.toProtocol, fpke] at hP0
  supp_cases hP0
  have closePure {prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput AdvQ AdvR) Bool} {s}
      (hp : prog = pure false) (h : (b', stFin) ∈ (Machine.closeEval
        ((execMachine (fpke validMsg dummy).toProtocol A κ ∅).runFrom prog s)).support) :
      b' = false := by
    subst hp
    uc_norm at h
    supp_cases h
    rfl
  have stage {α : Type} (Q : PKEState → Prop) (hQ : ∀ q s, Q s → Q (PKEState.backdoor dummy q s).2)
      (p : ProbOracleComp (netSpec AdvQ AdvR) α) :=
    @fpke_liftNet_invariant AdvQ AdvR α validMsg dummy A κ Q hQ p
  dsimp only [pkeDecCorrectProgram] at hprog
  supp_cases hprog [Machine.runFrom_bind, Machine.closeEval_bind]
    with ⟨⟨_, st₁⟩, hkg, ⟨_, st₂⟩, hdelKg, ⟨pkOut, st₃⟩, hpkPoll, hafter⟩
  obtain ⟨-, h₁⟩ := mem_support_runFrom_queryParty_fpke hkg
  have hK : PKEKeyInv κ st₂.2 := stage _ (fun q _ h => h.backdoor dummy q) _
    (by simp [h₁, hP0, PKEKeyInv, PKEState.input]) hdelKg
  obtain ⟨rfl, h₃⟩ := mem_support_runFrom_queryParty_fpke hpkPoll
  rcases hK with h₂ | ⟨pk, h₂⟩ <;>
    simp only [h₂, PKEState.input, PKEState.keyed, ↓reduceIte] at hafter h₃
  · exact closePure rfl hafter
  supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind]
    with ⟨⟨m, st₄⟩, hmsg, hafter⟩
  have h₄ : st₄.2 = .keyed κ pk := stage (· = .keyed κ pk)
    (fun q _ h => h ▸ PKEState.backdoor_keyed dummy q κ pk) _ h₃ hmsg
  split_ifs at hafter with hval
  · exact closePure rfl hafter
  supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind]
    with ⟨⟨_, st₅⟩, henc, ⟨_, st₆⟩, hdelEnc, ⟨ctOut, st₇⟩, hctPoll, hafter⟩
  obtain ⟨-, h₅⟩ := mem_support_runFrom_queryParty_fpke henc
  have hE : PKEEncInv κ pk m st₆.2 := stage _ (fun q _ h => h.backdoor dummy q) _
    (by simp_all [PKEEncInv, PKEState.input, PKEState.keyed]) hdelEnc
  obtain ⟨rfl, h₇⟩ := mem_support_runFrom_queryParty_fpke hctPoll
  rcases hE with h₆ | ⟨c, h₆⟩ <;>
    simp only [h₆, PKEState.input, PKEState.keyed, one_ne_zero, ↓reduceIte] at hafter h₇
  · exact closePure rfl hafter
  supp_cases hafter [Machine.runFrom_bind, Machine.closeEval_bind]
    with ⟨⟨_, st₈⟩, hdec, ⟨_, st₉⟩, hdelDec, ⟨decOut, st₁₀⟩, hdecPoll, hfin⟩
  obtain ⟨-, h₈⟩ := mem_support_runFrom_queryParty_fpke hdec
  have hD : PKEDecInv κ pk m c st₉.2 := stage _ (fun q _ h => h.backdoor dummy q) _
    (by simp_all [PKEDecInv, PKEState.input, PKEState.keyed]) hdelDec
  obtain ⟨rfl, -⟩ := mem_support_runFrom_queryParty_fpke hdecPoll
  rcases hD with h₉ | h₉ <;>
    exact closePure (by simp [h₉, PKEState.input, PKEState.keyed]) hfin

end Cslib.Crypto.Protocols.UC
