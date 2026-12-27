/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security for Pointcheval–Sanders randomizable signatures

This module equips `CslibFrontier.Crypto.Computational.PointchevalSandersSig` with concrete
`Signature.Scheme` packaging, `Game.IndistinguishableWithin` unlinkability and hiding bounds,
exact `q = 2` EUF-CMA/SUF-CMA equality, and explicit `1`-query / `0`-query concrete attack forgers:

* **Typed `Signature.Scheme` packaging (`psScheme`)**: turns `PointchevalSandersSig.Params` over
  groups of prime order `q` into a `Signature.Scheme` wrapping the standard `eufCmaExperiment` and
  `sufCmaExperiment` games of `CslibFrontier.Crypto.Computational.Signature.Scheme`
  ([BonehShoup2023], Attack Game 13.1, Section 13.1.1), proving `psScheme_correct`.
* **`q = 2` uniqueness boundary (`psSufCmaGame_eq_psEufCmaGame_of_q_eq_two`)**: equates
  `psSufCmaGame` and `psEufCmaGame` pointwise whenever `q n = 2`, the pairing is nondegenerate at
  `g₂`, and `g₁ n` generates `G₁ n`.
* **Re-randomization unlinkability & commitment hiding (`Game.IndistinguishableWithin`, error
  `0`)**: `psRerandUnlinkability_indistinguishableWithin` and
  `psCommitHiding_indistinguishableWithin` hold over arbitrary distinguisher resource predicates
  `Within`.
* **Explicit concrete attack forgers**: `psRerandSufForger` makes `1` signing query, loses
  `psEufCmaGame` (`= PMF.pure false`), and wins `psSufCmaGame` (`= PMF.pure true`) whenever
  `2 < q n` and `g₁ n ≠ 0` (refuting `Game.SuccWithin` over any `Within` admitting
  `psRerandSufForger`); `psZeroPairForger` makes `0` signing queries and wins `psEufCmaGame` with
  probability `1` whenever `pair (g₁ n) g₂ = 0` and `g₁ n ≠ 0`.

Note: because `Signature.Forger` allows arbitrary Lean functions of the public key, query-count
bounds alone do not establish unforgeability; accordingly, this module treats query bounds and
game-level refutations for explicit forgers alongside exact `0`-error distributional bounds, leaving
computational reductions to encoded word-level representations.

## Main definitions

* `Cslib.Crypto.PointchevalSandersSig.psScheme`: canonical `Signature.Scheme` for `Params`.
* `Cslib.Crypto.PointchevalSandersSig.psEufCmaGame`,
  `Cslib.Crypto.PointchevalSandersSig.psSufCmaGame`: concrete EUF-CMA and SUF-CMA games.
* `Cslib.Crypto.PointchevalSandersSig.psRerandUnlinkabilityGame`,
  `Cslib.Crypto.PointchevalSandersSig.psCommitHidingGame`: concrete re-randomization
  unlinkability and Pedersen-style commitment hiding games.
* `Cslib.Crypto.PointchevalSandersSig.psRerandSufForger`,
  `Cslib.Crypto.PointchevalSandersSig.psZeroPairForger`: explicit `1`-query SUF malleability and
  `0`-query degenerate-pairing forgers.

## Main results

* `Cslib.Crypto.PointchevalSandersSig.psScheme_correct`: correctness of `psScheme` when `g₁ ≠ 0`.
* `Cslib.Crypto.PointchevalSandersSig.psSufCmaGame_eq_psEufCmaGame_of_q_eq_two`: pointwise
  equality of `psSufCmaGame` and `psEufCmaGame` when `q n = 2`.
* `Cslib.Crypto.PointchevalSandersSig.psRerandUnlinkability_indistinguishableWithin`,
  `Cslib.Crypto.PointchevalSandersSig.psCommitHiding_indistinguishableWithin`: `0`-error
  unlinkability and hiding over arbitrary `Within`.
* `Cslib.Crypto.PointchevalSandersSig.isQueryBounded_psRerandSufForger`,
  `Cslib.Crypto.PointchevalSandersSig.psEufCmaGame_psRerandSufForger_eq_pure_false`,
  `Cslib.Crypto.PointchevalSandersSig.psSufCmaGame_psRerandSufForger_eq_pure_true`,
  `Cslib.Crypto.PointchevalSandersSig.not_psSufCma_succWithin_of_rerand`: EUF/SUF separation.
* `Cslib.Crypto.PointchevalSandersSig.isQueryBounded_psZeroPairForger`,
  `Cslib.Crypto.PointchevalSandersSig.not_psEufCma_succWithin_of_zeroPair`: degenerate-pairing
  attack refutation.

## References

* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6, 2023 (Attack Game 13.1, Section 13.1.1 — standard signature EUF-CMA/SUF-CMA
  experiment definitions wrapped via `CslibFrontier.Crypto.Computational.Signature.Scheme`).
-/

public section

namespace Cslib.Crypto.PointchevalSandersSig

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section SchemeInstances

variable {q r : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [Module (ZMod q) G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]

/-- Canonical `Signature.Scheme` derived from `PointchevalSandersSig.Params` over a prime-order
pairing with base `g₁ : G₁`, uniform `(ZMod q)`/`(Fin r → ZMod q)` secret key, and uniform
`(ZMod q)ˣ` blinding base scalar. -/
@[expose] noncomputable def psScheme (P : Params q G₁ G₂ GT) (g₁ : G₁) :
    Signature.Scheme (PublicKey G₂ r) (SecretKey q r) (Fin r → ZMod q) (Sig G₁) where
  keyGen := do
    let x ← ProbComp.uniform (ZMod q)
    let y ← ProbComp.uniform (Fin r → ZMod q)
    let sk : SecretKey q r := ⟨x, y⟩
    return (P.publicKey sk, sk)
  sign sk m :=
    (fun u : (ZMod q)ˣ => sign sk m ((u : ZMod q) • g₁)) <$> ProbComp.uniform (ZMod q)ˣ
  verify pk m s := decide (P.Verify pk m s)

private theorem mem_support_psScheme_keyGen {P : Params q G₁ G₂ GT} {g₁ : G₁}
    {keys : PublicKey G₂ r × SecretKey q r}
    (hkeys : keys ∈ (ProbComp.eval (psScheme (r := r) P g₁).keyGen).support) :
    ∃ x : ZMod q, ∃ y : Fin r → ZMod q, keys = (P.publicKey ⟨x, y⟩, ⟨x, y⟩) := by
  supp_cases hkeys [psScheme] with ⟨x, y, rfl⟩
  exact ⟨x, y, rfl⟩

/-- `psScheme` is correct whenever `g₁ ≠ 0`. -/
theorem psScheme_correct (P : Params q G₁ G₂ GT) {g₁ : G₁} (hg₁ : g₁ ≠ 0) :
    (psScheme (r := r) P g₁).Correct := by
  intro keys hkeys m σ hσ
  obtain ⟨x, y, rfl⟩ := mem_support_psScheme_keyGen hkeys
  supp_cases hσ [psScheme] with ⟨u, rfl⟩
  simp only [psScheme, decide_eq_true_eq]
  exact P.verify_sign ⟨x, y⟩ m (smul_ne_zero u.ne_zero hg₁)

end SchemeInstances

section ConcreteForgeryGames

variable {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime] {G₁ G₂ GT : ℕ → Type}
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
  [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
  [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]

/-- Concrete EUF-CMA game family (`Game`) for `psScheme`. -/
@[expose] noncomputable def psEufCmaGame
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (Sig (G₁ n))) (n : ℕ) : Game :=
  letI : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((psScheme (r := r n) (P n) (g₁ n)).eufCmaExperiment (A n))

/-- Concrete SUF-CMA game family (`Game`) for `psScheme`. -/
@[expose] noncomputable def psSufCmaGame
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (Sig (G₁ n))) (n : ℕ) : Game :=
  letI : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  ProbComp.eval ((psScheme (r := r n) (P n) (g₁ n)).sufCmaExperiment (A n))

/-- When `q n = 2` and the pairing is nondegenerate at `(P n).g₂` with `g₁ n` generating
`G₁ n`, SUF-CMA and EUF-CMA coincide at `n` (`(ZMod 2)ˣ = {1}`). -/
theorem psSufCmaGame_eq_psEufCmaGame_of_q_eq_two
    {P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)} {g₁ : ∀ n, G₁ n}
    {n : ℕ} (hq2 : q n = 2)
    (hnd : ∀ a : G₁ n, (P n).pair a (P n).g₂ = 0 → a = 0)
    (hgen : ∀ a : G₁ n, ∃ u : ZMod (q n), a = u • g₁ n)
    (A : ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
      (Sig (G₁ n))) :
    psSufCmaGame P g₁ A n = psEufCmaGame P g₁ A n := by
  let _ : Inhabited (Sig (G₁ n)) := ⟨⟨0, 0⟩⟩
  dsimp only [psSufCmaGame, psEufCmaGame, Signature.Scheme.sufCmaExperiment,
    Signature.Scheme.eufCmaExperiment]
  refine forgeExperiment_freshPair_eq_freshMessage_of_unique
    (fun keys hkeys m σ hv log program hprog σ' hσ' => ?_) (A n)
  obtain ⟨x, y, hxy⟩ := mem_support_psScheme_keyGen hkeys
  rw [hxy] at hv hprog
  by_cases hg₁ : g₁ n = 0
  · simp only [psScheme, decide_eq_true_eq] at hv
    obtain ⟨u, hu⟩ := hgen σ.σ₁
    exact absurd (hu.trans (by rw [hg₁, smul_zero])) hv.1
  · simp only [psScheme, decide_eq_true_eq] at hv
    obtain ⟨u, rfl⟩ := ((P n).verify_iff_exists_sign hnd hg₁ hgen ⟨x, y⟩ m σ).mp hv
    simp only [Signer.ofSign, Option.some.injEq] at hprog
    subst hprog
    supp_cases hσ' [psScheme] with ⟨u', rfl⟩
    have hu2 : ∀ w : (ZMod (q n))ˣ, w = 1 := fun w => Units.ext <| by
      have : NeZero (q n) := ⟨Nat.Prime.ne_zero Fact.out⟩
      have hlt : (w : ZMod (q n)).val < 2 := hq2 ▸ ZMod.val_lt (w : ZMod (q n))
      have hnz : (w : ZMod (q n)).val ≠ 0 := fun hz =>
        w.ne_zero (by simpa [hz] using (ZMod.natCast_zmod_val (w : ZMod (q n))).symm)
      have h1 : (w : ZMod (q n)).val = 1 := by omega
      simpa [h1] using (ZMod.natCast_zmod_val (w : ZMod (q n))).symm
    rw [hu2 u', hu2 u]

end ConcreteForgeryGames

section UnlinkabilityAndHiding

private theorem bind_eval_eq_of_map_eq {α β γ : Type*} (p : PMF α) (f₀ f₁ : α → β)
    (D : β → ProbComp γ) (h : p.map f₀ = p.map f₁) :
    p.bind (fun x => ProbComp.eval (D (f₀ x))) = p.bind (fun x => ProbComp.eval (D (f₁ x))) := by
  calc p.bind (fun x => ProbComp.eval (D (f₀ x)))
      = (p.map f₀).bind (fun y => ProbComp.eval (D y)) :=
        (PMF.bind_map p f₀ (fun y => ProbComp.eval (D y))).symm
    _ = (p.map f₁).bind (fun y => ProbComp.eval (D y)) := by rw [h]
    _ = p.bind (fun x => ProbComp.eval (D (f₁ x))) :=
        PMF.bind_map p f₁ (fun y => ProbComp.eval (D y))

/-- Re-randomization unlinkability game: draws a uniform nonzero scalar `t` and feeds `rerand t s`
to distinguisher `D n`. -/
@[expose] noncomputable def psRerandUnlinkabilityGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    (s : ∀ n, Sig (G₁ n)) (D : ∀ n, Sig (G₁ n) → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))ˣ).bind fun t =>
    ProbComp.eval (D n (rerand (t : ZMod (q n)) (s n)))

/-- **Concrete `0`-error signature re-randomization unlinkability (`Game.IndistinguishableWithin`,
error `0`)** over arbitrary distinguisher resource predicate `Within`. -/
theorem psRerandUnlinkability_indistinguishableWithin {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    (hnd : ∀ n (a : G₁ n), (P n).pair a (P n).g₂ = 0 → a = 0)
    (hgen : ∀ n (a : G₁ n), ∃ u : ZMod (q n), a = u • g₁ n)
    (sk : ∀ n, SecretKey (q n) (r n)) (m : ∀ n, Fin (r n) → ZMod (q n))
    (s₀ s₁ : ∀ n, Sig (G₁ n))
    (hs₀ : ∀ n, (P n).Verify ((P n).publicKey (sk n)) (m n) (s₀ n))
    (hs₁ : ∀ n, (P n).Verify ((P n).publicKey (sk n)) (m n) (s₁ n))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, Sig (G₁ n) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (psRerandUnlinkabilityGame (q := q) s₀)
      (psRerandUnlinkabilityGame (q := q) s₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : psRerandUnlinkabilityGame (q := q) s₀ D n =
      psRerandUnlinkabilityGame (q := q) s₁ D n :=
    bind_eval_eq_of_map_eq (PMF.uniformOfFintype (ZMod (q n))ˣ)
      (fun t : (ZMod (q n))ˣ => rerand (t : ZMod (q n)) (s₀ n))
      (fun t : (ZMod (q n))ˣ => rerand (t : ZMod (q n)) (s₁ n)) (D n)
      ((P n).map_rerand_eq_map_rerand (hnd n) (hgen n) (sk n) (m n) (hs₀ n) (hs₁ n))
  rw [hdist, Game.advantage_self]

/-- Commitment hiding game: draws uniform `s : ZMod (q n)` and feeds `commit g₁ Y₁ s m` to
distinguisher `D n`. -/
@[expose] noncomputable def psCommitHidingGame {q r : ℕ → ℕ} [∀ n, NeZero (q n)]
    {G₁ : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    (g₁ : ∀ n, G₁ n) (y : ∀ n, Fin (r n) → ZMod (q n)) (m : ∀ n, Fin (r n) → ZMod (q n))
    (D : ∀ n, G₁ n → ProbComp Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun s =>
    ProbComp.eval (D n (commit (g₁ n) (fun i => y n i • g₁ n) s (m n)))

/-- **Concrete `0`-error commitment hiding (`Game.IndistinguishableWithin`, error `0`)** over
arbitrary distinguisher resource predicate `Within` and modulus `q n ≠ 0`. -/
theorem psCommitHiding_indistinguishableWithin {q r : ℕ → ℕ} [∀ n, NeZero (q n)]
    {G₁ : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    (g₁ : ∀ n, G₁ n) (y m₀ m₁ : ∀ n, Fin (r n) → ZMod (q n))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, G₁ n → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (psCommitHidingGame g₁ y m₀) (psCommitHidingGame g₁ y m₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : psCommitHidingGame g₁ y m₀ D n = psCommitHidingGame g₁ y m₁ D n :=
    bind_eval_eq_of_map_eq (PMF.uniformOfFintype (ZMod (q n)))
      (fun s => commit (g₁ n) (fun i => y n i • g₁ n) s (m₀ n))
      (fun s => commit (g₁ n) (fun i => y n i • g₁ n) s (m₁ n)) (D n)
      ((map_commit (g₁ n) (y n) (m₀ n)).trans (map_commit (g₁ n) (y n) (m₁ n)).symm)
  rw [hdist, Game.advantage_self]

end UnlinkabilityAndHiding

section SharpnessAndMalleabilityAttacks

/-- `1`-query re-randomization forger: queries `m = 0` once and outputs `(0, rerand 2 σ)`. -/
@[expose] def psRerandSufForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] :
    ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n)) (Sig (G₁ n)) :=
  fun n _ => do
    let σ ← ProbOracleComp.query (0 : Fin (r n) → ZMod (q n))
    return (0, rerand (2 : ZMod (q n)) σ)

/-- `psRerandSufForger n pk` makes at most `1` signing query for every public key `pk`. -/
theorem isQueryBounded_psRerandSufForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] (n : ℕ)
    (pk : PublicKey (G₂ n) (r n)) :
    (psRerandSufForger (q := q) (r := r) (G₁ := G₁) (G₂ := G₂) n pk).IsQueryBounded 1 := by
  dsimp only [psRerandSufForger, ProbOracleComp.IsQueryBounded]
  exact ((ProbOracleComp.IsQueryBounded.query _).bind fun σ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp)

section ForgerGames

variable {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime] {G₁ G₂ GT : ℕ → Type}
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
  [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
  [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]

private theorem runLogWith_psRerandSufForger [∀ n, Inhabited (Sig (G₁ n))]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n) (n : ℕ)
    (pk : PublicKey (G₂ n) (r n)) (sk : SecretKey (q n) (r n)) :
    ProbComp.eval ((psRerandSufForger (q := q) (r := r)
        (G₁ := G₁) (G₂ := G₂) n pk).runLogWith
        (Signer.ofSign (psScheme (r := r n) (P n) (g₁ n)).sign sk)) =
      (PMF.uniformOfFintype (ZMod (q n))ˣ).map fun u : (ZMod (q n))ˣ =>
        let σ := sign sk 0 ((u : ZMod (q n)) • g₁ n)
        ((0, rerand (2 : ZMod (q n)) σ), [(0, σ)]) := by
  dsimp only [psRerandSufForger, ProbOracleComp.runLogWith, ProbOracleComp.runState,
    ProbOracleComp.query]
  simp only [interp_norm, ProbOracleComp.logOracle_run, Signer.ofSign_apply, psScheme, pmf_norm,
    ProbComp.eval_uniform, List.nil_append]
  rfl

/-- `psRerandSufForger` always loses `psEufCmaGame` (`= PMF.pure false`), because its queried
message `0` appears in the signing log. -/
theorem psEufCmaGame_psRerandSufForger_eq_pure_false
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n) (n : ℕ) :
    psEufCmaGame (r := r) P g₁ (psRerandSufForger (r := r)) n = PMF.pure false := by
  let _ : ∀ k, Inhabited (Sig (G₁ k)) := fun _ => ⟨⟨0, 0⟩⟩
  refine Game.succProbability_eq_zero_iff.mp <|
    Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [psEufCmaGame, Signature.Scheme.eufCmaExperiment, eval_forgeExperiment_eq,
    runLogWith_psRerandSufForger]
  simp [freshMessage]

/-- When `2 < q n` and `g₁ n ≠ 0`, `psRerandSufForger` wins `psSufCmaGame` with probability `1`
(`= PMF.pure true`), separating `psSufCmaGame` from `psEufCmaGame` in `1` query. -/
theorem psSufCmaGame_psRerandSufForger_eq_pure_true
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) {g₁ : ∀ n, G₁ n}
    {n : ℕ} (hq : 2 < q n) (hg₁ : g₁ n ≠ 0) :
    psSufCmaGame (r := r) P g₁ (psRerandSufForger (r := r)) n = PMF.pure true := by
  let _ : ∀ k, Inhabited (Sig (G₁ k)) := fun _ => ⟨⟨0, 0⟩⟩
  refine Game.succProbability_eq_one_iff.mp (Game.succProbability_eq_one_of_support fun b hb => ?_)
  supp_cases hb [psSufCmaGame, Signature.Scheme.sufCmaExperiment, eval_forgeExperiment_eq,
    runLogWith_psRerandSufForger] with ⟨keys, hkey, _, ⟨u, rfl⟩, rfl⟩
  obtain ⟨x, y, rfl⟩ := mem_support_psScheme_keyGen hkey
  have : NeZero (q n) := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h2ne {b : ℕ} (hb : b < 2) : (2 : ZMod (q n)) ≠ (b : ZMod (q n)) := fun h => by
    have hval : ((2 : ℕ) : ZMod (q n)).val = (b : ZMod (q n)).val := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hq, ZMod.val_natCast_of_lt (hb.trans hq)] at hval
    omega
  have hu0 : ((u : ZMod (q n)) • g₁ n) ≠ 0 := smul_ne_zero u.ne_zero hg₁
  have hv : (psScheme (r := r n) (P n) (g₁ n)).verify ((P n).publicKey ⟨x, y⟩) 0
      (rerand (2 : ZMod (q n)) (sign ⟨x, y⟩ 0 ((u : ZMod (q n)) • g₁ n))) = true := by
    simp only [psScheme, decide_eq_true_eq]
    exact ((P n).verify_rerand_iff (by simpa using h2ne (b := 0) (by decide))
      ((P n).publicKey ⟨x, y⟩) 0 _).mpr ((P n).verify_sign ⟨x, y⟩ 0 hu0)
  have hfresh : freshPair (0 : Fin (r n) → ZMod (q n))
      (rerand (2 : ZMod (q n)) (sign ⟨x, y⟩ 0 ((u : ZMod (q n)) • g₁ n)))
      [(0, sign ⟨x, y⟩ 0 ((u : ZMod (q n)) • g₁ n))] = true := by
    simp only [freshPair, decide_eq_true_eq, List.mem_singleton, Prod.mk.injEq, true_and]
    intro heq
    have h1 := congrArg Sig.σ₁ heq
    dsimp only [rerand, sign] at h1
    have hsub : ((2 : ZMod (q n)) - 1) • ((u : ZMod (q n)) • g₁ n) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h1
    rcases smul_eq_zero.mp hsub with hzero | hbase
    · rw [← one_add_one_eq_two, add_sub_cancel_right] at hzero
      exact one_ne_zero hzero
    · exact hu0 hbase
  dsimp only
  rw [hv, Bool.true_and]
  exact hfresh

/-- **Concrete `Game.SuccWithin` SUF-CMA refutation via `psRerandSufForger`**: over any resource
predicate `Within` admitting `psRerandSufForger` at `(n₀, r₀)` with `2 < q n₀`, `g₁ n₀ ≠ 0`, and
`ε n₀ r₀ < 1`, `psSufCmaGame` is not `(Within, ε)`-secure. -/
theorem not_psSufCma_succWithin_of_rerand
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
        (Sig (G₁ n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (n₀ : ℕ) (r₀ : Resource) (hq : 2 < q n₀) (hg₁ : g₁ n₀ ≠ 0)
    (hw : Within n₀ r₀ psRerandSufForger) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (psSufCmaGame P g₁) Within ε := by
  intro hsec
  exact (not_le_of_gt hε) ((Game.succProbability_eq_one_iff.mpr
    (psSufCmaGame_psRerandSufForger_eq_pure_true (r := r) P hq hg₁)).symm.trans_le
    (hsec n₀ r₀ psRerandSufForger hw))

end ForgerGames

/-- `0`-query existential forger outputting `(0, ⟨g₁ n, 0⟩)` against a degenerate pairing. -/
@[expose] def psZeroPairForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] (g₁ : ∀ n, G₁ n) :
    ∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n)) (Sig (G₁ n)) :=
  fun n _ => pure (0, ⟨g₁ n, 0⟩)

/-- `psZeroPairForger g₁ n pk` makes `0` signing queries for every public key `pk`. -/
theorem isQueryBounded_psZeroPairForger {q r : ℕ → ℕ} {G₁ G₂ : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] (g₁ : ∀ n, G₁ n) (n : ℕ) (pk : PublicKey (G₂ n) (r n)) :
    (psZeroPairForger (q := q) (r := r) (G₁ := G₁) (G₂ := G₂) g₁ n pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- **Exact `= 1` degenerate-pairing break**: when `(P n₀).pair (g₁ n₀) (P n₀).g₂ = 0` and
`g₁ n₀ ≠ 0`, `psZeroPairForger` makes `0` queries and wins `psEufCmaGame` with probability `1`. -/
theorem not_psEufCma_succWithin_of_zeroPair {q r : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (g₁ : ∀ n, G₁ n)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ n, Signature.Forger (PublicKey (G₂ n) (r n)) (Fin (r n) → ZMod (q n))
        (Sig (G₁ n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (n₀ : ℕ) (r₀ : Resource) (hpair : (P n₀).pair (g₁ n₀) (P n₀).g₂ = 0) (hg₁ : g₁ n₀ ≠ 0)
    (hw : Within n₀ r₀ (psZeroPairForger g₁)) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (psEufCmaGame P g₁) Within ε := by
  let _ : Inhabited (Sig (G₁ n₀)) := ⟨⟨0, 0⟩⟩
  refine Game.SuccWithin.not_of_lt n₀ r₀ (psZeroPairForger g₁) hw (lt_of_lt_of_eq hε ?_)
  refine (Game.succProbability_eq_one_of_support fun b hb => ?_).symm
  supp_cases hb [psEufCmaGame, Signature.Scheme.eufCmaExperiment, eval_forgeExperiment_eq,
    psZeroPairForger, ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure] with
    ⟨keys, hkeys, rfl⟩
  obtain ⟨x, y, rfl⟩ := mem_support_psScheme_keyGen hkeys
  have hv : (psScheme (r := r n₀) (P n₀) (g₁ n₀)).verify
      ((P n₀).publicKey ⟨x, y⟩) 0 ⟨g₁ n₀, 0⟩ = true := by
    simp only [psScheme, decide_eq_true_eq, Params.verify_publicKey_iff]
    refine ⟨hg₁, ?_⟩
    simp [map_smul, hpair]
  simp [hv, freshMessage]

end SharpnessAndMalleabilityAttacks

end Cslib.Crypto.PointchevalSandersSig
