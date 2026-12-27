/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WordSignature.OneTime
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.StatefulPRHL
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Trace
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete 1-query transfer and malleability breaks for word-level one-time signatures

Complements `CslibFrontier.Crypto.Computational.WordSignature.OneTime` with a finite concrete
`1`-query transfer and conditional `0`-query and `1`-query existential forgery / malleability breaks
for `Cslib.Crypto.WordSignatureScheme`:

* **Concrete `1`-query EUF-from-SUF transfer (`succProbability_eufCma_le_sufOneTime_of_oneQuery`,
  `succWithin_eufCma_of_sufOneTime_oneQuery`)**: for any forger making at most `1` signing query
  (`IsQueryBounded 1` / `Game.WithinAllQueries n 1`), `WordSignatureScheme.eufCmaGame` accepts
  with probability at most `WordSignatureScheme.sufOneTimeGame`.
  `succWithin_eufCma_of_sufOneTime_oneQuery` lifts this pointwise across any adversary class
  `Within` restricted to `1`-query forgers.
* **Scope note (`#4088` / `#5285`)**: query-count bounds (`IsQueryBounded`, `Game.WithinAllQueries`)
  do not bound running time or encoded machine/control-state size. On standard-model public-key
  schemes, pure query-only concrete assumptions collapse to trivial bounds (`≥ 1` via `0`-query
  forging), so computational instantiations of `Within` in
  `succWithin_eufCma_of_sufOneTime_oneQuery` must explicitly bound both runtime and adversary
  description size.
* **`1`-query malleability break (`tweakOneTimeForger`)**: queries `msg n` once and outputs
  `(msg n, tweak n pk sig)`. It unconditionally loses `eufCmaGame` (`PMF.pure false`) while
  winning `sufOneTimeGame` with probability `1` (`PMF.pure true`) whenever `tweak` yields a
  distinct verifying signature, refuting `OneTimeSUFCMA` when `msg` and `tweak` are
  polynomial-time computable (and yielding concrete `Game.SuccWithin` refutations via
  `Game.SuccWithin.not_of_lt` for any matching `Within`). This witnesses a single-forger game
  difference and breaks `OneTimeSUFCMA`; it does not exhibit an `EUFCMA`-preserving scheme.
* **`0`-query existential forgery break (`constOneTimeForger`)**: breaks `sufOneTimeGame` with
  probability `1` in `0` signing queries when verification accepts a chosen pair
  `(msg n pk, sig n pk)`.

## Main definitions

* `Cslib.Crypto.WordSignatureScheme.tweakOneTimeForger`: `1`-query signature-tweaking word forger.
* `Cslib.Crypto.WordSignatureScheme.constOneTimeForger`: `0`-query chosen-pair word forger.

## Main results

* `Cslib.Crypto.WordSignatureScheme.succProbability_eufCma_le_sufOneTime_of_oneQuery`:
  `1`-query `eufCmaGame ≤ sufOneTimeGame` concrete inequality.
* `Cslib.Crypto.WordSignatureScheme.succWithin_eufCma_of_sufOneTime_oneQuery`:
  concrete `Within`-bounded `1`-query transfer from `sufOneTimeGame` to `eufCmaGame`.
* `Cslib.Crypto.WordSignatureScheme.withinAllQueries_tweakOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.isOraclePPT_tweakOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.eval_eufCmaGame_tweakOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true`,
  `Cslib.Crypto.WordSignatureScheme.not_oneTimeSUFCMA_of_malleable`: `1`-query malleability break
  against `OneTimeSUFCMA` (and `eufCmaGame` vs. `sufOneTimeGame` outcome difference).
* `Cslib.Crypto.WordSignatureScheme.withinAllQueries_constOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.isOraclePPT_constOneTimeForger`,
  `Cslib.Crypto.WordSignatureScheme.eval_sufOneTimeGame_constOneTimeForger_eq_pure_true`:
  `0`-query existential forgery break.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 13.1.1 (Attack Game 13.2, Definition 13.3, p. 530) and
  Chapter 14 (Definition 14.2, p. 584).
-/

public section

namespace Cslib.Crypto.WordSignatureScheme

open Probability OracleComp Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete 1-query EUF-CMA transfer from `sufOneTimeGame` -/

/-- For any `≤ 1`-query forger, `eufCmaGame` success probability is at most `sufOneTimeGame`
success probability. -/
theorem succProbability_eufCma_le_sufOneTime_of_oneQuery
    (S : WordSignatureScheme) (forger : Forger) (n : ℕ)
    (hq : ∀ pk, (forger n pk).IsQueryBounded 1) :
    Game.succProbability (ProbComp.eval (S.eufCmaGame forger n)) ≤
      Game.succProbability (ProbComp.eval (S.sufOneTimeGame forger n)) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [eufCmaGame, sufOneTimeGame, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun keys => mul_le_mul_of_nonneg_left ?_ zero_le
  let o₁ := OracleComp.traceHandler
    (fun q : Unit × List Bool => ProbComp.eval (S.sign keys.2 q.2)) fun q _ => [q.2]
  rw [show (fun q s => ProbComp.eval (S.signingOracle keys.2 q s)) = o₁ by
    funext _ _
    simp [o₁, signingOracle, SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
      PMF.map, Function.comp_def]]
  let μ₁ := ProbOracleComp.runWith o₁ (forger n keys.1) []
  refine (congrArg (· true) (Probability.PMF.map_congr_on_support μ₁
    (fun out => !out.2.contains out.1.1 && S.verify keys.1 out.1.1 out.1.2)
    (fun out => decide (out.2.length ≤ 1) &&
      (!out.2.contains out.1.1 && S.verify keys.1 out.1.1 out.1.2))
    fun out hout => by
      have hlen := ProbOracleComp.length_le_of_mem_support_runWith_traceHandler
        (hq keys.1) _ _ (fun _ _ => le_rfl) hout
      simp [show out.2.length ≤ 1 by simpa using hlen])).le.trans ?_
  refine Game.PRHL.rhl_map_true_le (Game.PRHL.rhl_runWith_until
    (fun s₁ s₂ => s₁ = s₂.map Prod.fst) (fun s₁ _ => 2 ≤ s₁.length)
    ?_ ?_ (fun _ _ _ hJ _ _ => hJ) (forger n keys.1) (Or.inl rfl)) ?_
  · rintro q _ (_ | ⟨p, ps⟩) rfl
    · simp only [o₁, OracleComp.traceHandler_apply, PMF.monad_map_eq_map, oneTimeSigningPairOracle,
        List.isEmpty_nil, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
      exact Game.PRHL.rhl_bind_same _ fun _ _ => Game.PRHL.rhl_pure (Or.inl ⟨rfl, rfl⟩)
    · refine Game.PRHL.rhl_prod fun _ hz _ _ => Or.inr ?_
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      simp
  · rintro _ _ _ hJ _ hz
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Nat.le_succ_of_le hJ
  · rintro _ _ (⟨hx, hmap⟩ | hJ) hwin
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, hx, hmap, List.mem_map, not_exists, not_and] at hwin ⊢
      exact ⟨fun hm => hwin.2.1 _ hm rfl, hwin.2.2⟩
    · exact absurd (of_decide_eq_true (Bool.and_eq_true _ _ ▸ hwin).1) (by omega)

/-- Concrete `Within`-bounded `1`-query transfer: for any adversary class `Within`, concrete
`sufOneTimeGame` security over `Within` implies concrete `eufCmaGame` security over `Within`
restricted to `1`-query forgers (`Game.WithinAllQueries n 1`).

Because `Game.WithinAllQueries` bounds neither running time nor description size, computational
instantiations of `Within` for standard-model public-key schemes must explicitly bound both runtime
and adversary description size. -/
theorem succWithin_eufCma_of_sufOneTime_oneQuery {Resource : Type*}
    (S : WordSignatureScheme) {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hsuf : Game.SuccWithin (fun forger n => ProbComp.eval (S.sufOneTimeGame forger n))
      Within ε) :
    Game.SuccWithin (fun forger n => ProbComp.eval (S.eufCmaGame forger n))
      (fun n r forger => Within n r forger ∧ Game.WithinAllQueries n 1 forger) ε := by
  rintro n r forger ⟨hw, hq⟩
  exact (succProbability_eufCma_le_sufOneTime_of_oneQuery S forger n hq).trans
    (hsuf n r forger hw)

/-! ### `1`-query malleability break witness (`tweakOneTimeForger`) -/

/-- A `1`-signing-query word forger that queries `msg n` once (reading up to `replyBound n` bits)
and outputs `(msg n, tweak n pk sig)`. -/
@[expose] def tweakOneTimeForger (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) : Forger :=
  fun n pk => do
    let sig ← List.take (replyBound n) <$> ProbOracleComp.query ((), msg n)
    return (msg n, tweak n pk sig)

/-- `tweakOneTimeForger` makes at most `1` signing query on every public key. -/
theorem withinAllQueries_tweakOneTimeForger (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    Game.WithinAllQueries n 1 (tweakOneTimeForger replyBound msg tweak) := fun _ =>
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query ((), msg n))).bind fun _ => .pure _ 0

/-- `tweakOneTimeForger` is uniformly strict oracle PPT whenever `replyBound`, `msg`, and
`tweak` are polynomial-time computable. -/
theorem isOraclePPT_tweakOneTimeForger {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary)
    {msg : ℕ → List Bool} (hmsg : ComputableInPolyTime msg encUnary encBits)
    {tweak : ℕ → List Bool → List Bool → List Bool}
    (htweak : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits) :
    IsOraclePPT (encProd encBits encBits) (tweakOneTimeForger replyBound msg tweak) := by
  dsimp only [encKeyedInput] at htweak
  realize_ppt [tweakOneTimeForger]

/-- `tweakOneTimeForger` unconditionally loses `eufCmaGame` (`PMF.pure false`) because its
output message `msg n` was queried to the signing oracle. -/
theorem eval_eufCmaGame_tweakOneTimeForger (S : WordSignatureScheme)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame (tweakOneTimeForger replyBound msg tweak) n) = PMF.pure false := by
  unfold eufCmaGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys _ => ?_
  simp only [tweakOneTimeForger, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure]
  dsimp only [signingOracle, SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
    StateT.run]
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    pmf_norm, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sig _ => ?_
  simp [List.contains_eq_mem]

/-- `tweakOneTimeForger` wins `sufOneTimeGame` with probability `1` (`PMF.pure true`) whenever for
every supported keypair `(pk, sk)` and signature `sig ← S.sign sk (msg n)`,
`sig.length ≤ replyBound n`, `tweak n pk sig ≠ sig`, and `S.verify pk (msg n) (tweak n pk sig)`.
-/
theorem eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true (S : WordSignatureScheme)
    (replyBound : ℕ → ℕ) (msg : ℕ → List Bool)
    (tweak : ℕ → List Bool → List Bool → List Bool) (n : ℕ)
    (htweak : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (msg n))).support,
        sig.length ≤ replyBound n ∧ tweak n keys.1 sig ≠ sig ∧
          S.verify keys.1 (msg n) (tweak n keys.1 sig) = true) :
    ProbComp.eval (S.sufOneTimeGame (tweakOneTimeForger replyBound msg tweak) n) =
      PMF.pure true := by
  unfold sufOneTimeGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  simp only [tweakOneTimeForger, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.interpret_pure,
    OracleComp.sumHandler, StateT.run_bind, StateT.run_map, StateT.run_pure]
  dsimp only [oneTimeSigningPairOracle, StateT.run]
  simp only [List.isEmpty_nil, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, pmf_norm, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sig hsig => ?_
  obtain ⟨hlen, hne, hv⟩ := htweak keys hkeys sig hsig
  rw [List.take_of_length_le hlen]
  simp [hne, hv, List.contains_eq_mem]

/-- Asymptotic `¬ OneTimeSUFCMA` break from polynomial-time signature tweaking. -/
theorem not_oneTimeSUFCMA_of_malleable {S : WordSignatureScheme}
    {msg : ℕ → List Bool} {tweak : ℕ → List Bool → List Bool → List Bool}
    (hmsg : ComputableInPolyTime msg encUnary encBits)
    (htweakPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (htweak : ∃ᶠ n in Filter.atTop,
      ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (msg n))).support,
        tweak n keys.1 sig ≠ sig ∧
          S.verify keys.1 (msg n) (tweak n keys.1 sig) = true) :
    ¬ S.OneTimeSUFCMA := by
  intro hsuf
  obtain ⟨signBound, hsignBound_poly, hsignBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  let replyBound : ℕ → ℕ := fun n => signBound n (msg n).length
  have hbound : ComputableInPolyTime replyBound encUnary encUnary :=
    hsignBound_poly.comp
      ((ComputableInPolyTime.of_eq (encOut := encUnary) fun _ => rfl).prod
        (ComputableInPolyTime.length_bits_comp hmsg))
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero ?_
    (hsuf.negligible (tweakOneTimeForger replyBound msg tweak)
      (isOraclePPT_tweakOneTimeForger hbound hmsg htweakPoly))
  refine htweak.mono fun n hn => (Game.succProbability_eq_one_iff.mpr
    (eval_sufOneTimeGame_tweakOneTimeForger_eq_pure_true S replyBound msg tweak n
      fun keys hkeys sig hsig => ?_)).ge
  exact ⟨hsignBound n keys hkeys (msg n) sig hsig, hn keys hkeys sig hsig⟩

/-! ### `0`-query chosen-pair break (`constOneTimeForger`) -/

/-- A `0`-signing-query word forger outputting `(msg n pk, sig n pk)`. -/
@[expose] def constOneTimeForger (msg sig : ℕ → List Bool → List Bool) : Forger :=
  fun n pk => pure (msg n pk, sig n pk)

/-- `constOneTimeForger` makes zero signing queries on every public key. -/
theorem withinAllQueries_constOneTimeForger (msg sig : ℕ → List Bool → List Bool) (n : ℕ) :
    Game.WithinAllQueries n 0 (constOneTimeForger msg sig) :=
  fun _ => .pure _ 0

/-- `constOneTimeForger` is uniformly strict oracle PPT when `msg` and `sig` are polynomial-time
computable. -/
theorem isOraclePPT_constOneTimeForger {msg sig : ℕ → List Bool → List Bool}
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => msg p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hsig : ComputableInPolyTime (fun p : ℕ × List Bool => sig p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsOraclePPT (encProd encBits encBits) (constOneTimeForger msg sig) := by
  realize_ppt [constOneTimeForger]

/-- `constOneTimeForger` wins `sufOneTimeGame` with probability `1` (`PMF.pure true`) whenever
`S.verify pk (msg n pk) (sig n pk) = true` on every supported keypair. -/
theorem eval_sufOneTimeGame_constOneTimeForger_eq_pure_true (S : WordSignatureScheme)
    (msg sig : ℕ → List Bool → List Bool) (n : ℕ)
    (hver : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      S.verify keys.1 (msg n keys.1) (sig n keys.1) = true) :
    ProbComp.eval (S.sufOneTimeGame (constOneTimeForger msg sig) n) = PMF.pure true := by
  unfold sufOneTimeGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  simp [constOneTimeForger, hver keys hkeys, OracleComp.interpret_pure, StateT.run_pure,
    ProbComp.eval_pure]

end Cslib.Crypto.WordSignatureScheme
