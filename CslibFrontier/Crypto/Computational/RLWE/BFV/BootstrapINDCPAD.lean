/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Bootstrap
public import CslibFrontier.Crypto.Computational.RLWE.BFV.LeveledINDCPAD

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Unbounded-Depth Zero-Slack IND-CPA^D Equivalence for Bootstrapped BFV

Instantiates the stateful `IND-CPA^D` framework of
`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD` ([LiMicciancio2021]) for
single-modulus self-bootstrapped BFV ([Gentry2009], [Brakerski2012], [FanVercauteren2012],
[GentryHaleviSmart2012b]) over `Negacyclic (ZMod Q) d` with prime-power plaintext modulus `p ^ e`
and `r` noise-extraction digits, composing `CslibFrontier.Crypto.Computational.RLWE.BFV.Bootstrap`
with `CslibFrontier.Crypto.Computational.RLWE.BFV.LeveledINDCPAD` without duplicating leveled
operations or relinearization keys:

1. **Bootstrapped BFV scheme** (`BootstrapEvalKeys`, `BootstrapOp`, `bfvBootstrapMarginOk`,
   `bfvBootstrapOutBudget`, `bfvBootstrapKeyGen`, `bfvBootstrapEvalPlain`, `bfvBootstrapEvalCt`,
   `bfvBootstrapScheme`, `bfvBootstrapIdealDecComp`): wraps `LeveledEvalKeys` with a
   per-coefficient bootstrapping key `bk : Fin d → Ciphertext d Q` (reusing `leveled.rlk`), extends
   `CircuitOp d (p ^ e) m` with a unary in-place `Q → Q` `.bootstrap` gate, checks the computable
   integer margin `bfvBootstrapMarginOk` matching `bfvBootstrap_phase_and_noise_le` together with
   `bfvBudgetOk (p ^ e) Q bootOutBd`, runs `bfvBootstrap`, and resets the tracked `ℓ_∞` noise
   budget to `bfvBootstrapOutBudget`. All `.leveled` gates delegate directly to
   `bfvLeveledEvalPlain`, `bfvLeveledEvalCt`, and `validPair_eval`.
2. **Exact-decryption invariant and zero-slack `IND-CPA^D = IND-CPA` equivalence**
   (`ValidBootstrapEvalKeys`, `ValidBootstrapState`, `validBootstrapPair_eval`,
   `bfvBootstrap_indCPADSmudgingContract`, `indCPADRealGame_bfvBootstrap_eq_indCPAGame`,
   `indCPADAdvantage_bfvBootstrap_eq_indCPAAdvantage`,
   `indCPADGuessGame_bfvBootstrap_eq_indCPAGuessGame`): proves `INDCPADSmudgingContract` with
   `δ = 0` and exact distribution equality between the real `IND-CPA^D` game and the passive
   `IND-CPA` game of `toPassiveAdversary` for every adversary `A`, with no bound on decryption
   queries or multiplicative/bootstrapping depth.
3. **Necessity via lifted unguarded attack** (`bfvBootstrapUnguardedScheme`, `liftLeveledAdv`,
   `decQueryBounded_liftLeveledAdv`, `indCPADRealGame_bfvBootstrapUnguarded_liftLeveledAdv`,
   `indCPADAdvantage_bfvBootstrapUnguarded_eq_one`): removes the budget gate while keeping the same
   key generation, uniform-mask encryption, and plaintext/ciphertext evaluation, lifts any leveled
   adversary along `.leveled`, and reuses `indCPADAdvantage_bfvUnguarded_eq_one` to obtain exact
   `indCPADAdvantage = 1` in `1` decryption query.

## Scope

* `indCPADRealGame_bfvBootstrap_eq_indCPAGame` and
  `indCPADAdvantage_bfvBootstrap_eq_indCPAAdvantage` are exact game-law equivalences to passive
  `IND-CPA`, not standalone computational security bounds. Obtaining a computational bound
  requires:
  1. Restricting `Enc(m₀, m₁)` queries to matching effective budgets
     (`(bfvEffMsg (p ^ e) Q freshBd m₀).map Prod.fst =`
     `(bfvEffMsg (p ^ e) Q freshBd m₁).map Prod.fst`). Because `enc` exposes the effective budget
     tag (or `none`), `Enc(none, some (freshBd, 0))` distinguishes both games with `0` decryption
     queries (the equality still holds as `1 = 1`).
  2. An `IsOraclePPT` witness for `toPassiveAdversary` (since `INDCPADAdversary` is unbounded).
  3. Computational RLWE and circular/KDM assumptions for `bfvBootstrapKeyGen` (`rlk`, `autk`, `bk`)
     and fresh encryptions to bound `indCPAAdvantage`.
* Hypotheses are guarded by the regimes in which they are used:
  * If `p ^ e = 1`, `Negacyclic (ZMod 1) d` is a subsingleton; if
    `bfvBudgetOk (p ^ e) Q freshBd = false`, every `enc` and `eval` returns `none`. Hence
    `LeveledLawBounds` is guarded by `p ^ e ≠ 1 → bfvBudgetOk (p ^ e) Q freshBd = true →`.
  * If `bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = false` or
    `bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget ...) = false`, every `.bootstrap` gate returns
    `none` on valid ciphertexts (since `ValidTag` enforces `freshBd ≤ B` and
    `bfvBootstrapMarginOk` is antitone in `B`), so the `bkErrLaw` support bound and
    `ValidBootstrapEvalKeys` are guarded by both predicates; `p.Prime` and `p ^ (e + r) ∣ Q` are
    additionally guarded by `d ≠ 0 →` because at `d = 0`, `Negacyclic (ZMod Q) 0` and
    `Negacyclic (ZMod (p ^ e)) 0` are subsingletons.
* `[NeZero (p ^ e)]` is required for `d ≠ 0` because `p ^ e = 0` makes `bfvBudgetOk 0 Q B`
  trivially true while `BFV.decrypt 0` cannot recover `m` (at `d = 0`, `Negacyclic (ZMod 0) 0` is
  a subsingleton), matching
  `CslibFrontier/Crypto/Computational/RLWE/BFV/LeveledINDCPAD.lean`'s `[NeZero t]`; `[NeZero Q]` is
  required by `kskLaw` and uniform mask sampling. No positivity premise is required on `d` or `m`.
* `bfvBootstrapMarginOk` uses `2 * Q * ((p ^ r - 1) / 2)` on the right-hand side so that it implies
  `bfvBootstrap_phase_and_noise_le`'s `⌊(p ^ r - 1) / 2⌋` margin for both odd `p` and `p = 2` (for
  `p = 2` and `r ≥ 1`, `2 * ((2 ^ r - 1) / 2) = 2 ^ r - 2`, not `2 ^ r - 1`). As in
  `CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean`, the margin is unsatisfiable when
  `r = 0` or when `p = 2` and `r = 1`.
* `bfvBootstrapScheme` and `bfvBootstrapUnguardedScheme` are symmetric-key (`PK` holds `rlk`,
  `autk`, and `bk`), inherit full-polynomial coefficient-by-coefficient Beigel–Tarui bootstrapping
  from `CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean` (not packed prime-power CRT
  slots or Chen–Han polynomials), and define `evalCt` as `noncomputable` because `bfvBootstrap` is
  `noncomputable`. `bfvBootstrapUnguardedScheme` returns `0` / `⟨0, 0⟩` on invalid-arity `Eval`
  calls.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.BootstrapEvalKeys`: public evaluation keys combining `LeveledEvalKeys`
  with a per-coefficient bootstrapping key `bk : Fin d → Ciphertext d Q`.
* `Cslib.Crypto.RLWE.BFV.BootstrapOp`: operations extending `CircuitOp d t m` with unary
  in-place `.bootstrap`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapMarginOk`, `Cslib.Crypto.RLWE.BFV.bfvBootstrapOutBudget`:
  computable integer modulus-switching margin predicate and reset noise budget after bootstrapping.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapKeyGen`, `Cslib.Crypto.RLWE.BFV.bfvBootstrapEvalPlain`,
  `Cslib.Crypto.RLWE.BFV.bfvBootstrapEvalCt`, `Cslib.Crypto.RLWE.BFV.bfvBootstrapScheme`,
  `Cslib.Crypto.RLWE.BFV.bfvBootstrapIdealDecComp`: key generation (reusing `bfvLeveledKeyGen` and
  `Probability.PMF.pi`), gated plaintext/ciphertext evaluation, `ApproxHEScheme`, and ideal
  decryption simulator.
* `Cslib.Crypto.RLWE.BFV.ValidBootstrapEvalKeys`, `Cslib.Crypto.RLWE.BFV.ValidBootstrapState`:
  evaluation-key and `IND-CPA^D` state invariants.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapUnguardedScheme`, `Cslib.Crypto.RLWE.BFV.liftLeveledAdv`:
  unguarded bootstrapped BFV scheme and query-lifting adapter for leveled adversaries.

## Main results

* `Cslib.Crypto.RLWE.BFV.validBootstrapPair_eval`: preservation of `ValidPair` across both
  `.leveled` gates (delegated to `validPair_eval`) and `.bootstrap` gates (via
  `bfvBootstrap_phase_and_noise_le`).
* `Cslib.Crypto.RLWE.BFV.bfvBootstrap_indCPADSmudgingContract`: zero-slack (`δ = 0`)
  `INDCPADSmudgingContract` for `bfvBootstrapScheme`.
* `Cslib.Crypto.RLWE.BFV.indCPADRealGame_bfvBootstrap_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.BFV.indCPADAdvantage_bfvBootstrap_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.BFV.indCPADGuessGame_bfvBootstrap_eq_indCPAGuessGame`: exact unbounded-depth
  zero-slack equivalence between real `IND-CPA^D` and passive `IND-CPA`.
* `Cslib.Crypto.RLWE.BFV.decQueryBounded_liftLeveledAdv`,
  `Cslib.Crypto.RLWE.BFV.indCPADRealGame_bfvBootstrapUnguarded_liftLeveledAdv`,
  `Cslib.Crypto.RLWE.BFV.indCPADAdvantage_bfvBootstrapUnguarded_eq_one`: query-bound and game-law
  preservation for `liftLeveledAdv`, and exact `indCPADAdvantage = 1` attack on
  `bfvBootstrapUnguardedScheme`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer
  Science, vol. 7417, pp. 868–886, Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*][Gentry2009], Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing, STOC '09, pp. 169–178, ACM, 2009.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, Lecture Notes in
  Computer Science, vol. 7417, pp. 850–867, Springer, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], Advances in Cryptology – EUROCRYPT 2021, Lecture Notes in Computer
  Science, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Keys, Operations, and Bootstrapping Margin Gating -/

/-- Public evaluation keys for single-modulus bootstrapped BFV: wraps `LeveledEvalKeys` (reusing
`leveled.rlk` for bootstrapping) together with a per-coefficient bootstrapping key `bk` encrypting
`s_j • 1` modulo `p ^ (e + r)` under `castPoly s`. -/
structure BootstrapEvalKeys (d Q ksLen m : ℕ) where
  /-- Leveled relinearization and Galois automorphism keys. -/
  leveled : LeveledEvalKeys d Q ksLen m
  /-- Per-coefficient bootstrapping key encrypting `s_j • 1` modulo `p ^ (e + r)`. -/
  bk : Fin d → Ciphertext d Q

/-- Operation set for bootstrapped BFV: delegates leveled arithmetic and Galois automorphisms to
`CircuitOp d t m` and adds a unary in-place `Q → Q` `.bootstrap` gate. -/
inductive BootstrapOp (d t m : ℕ) : Type
  /-- Any leveled arithmetic or Galois automorphism gate. -/
  | leveled (op : CircuitOp d t m)
  /-- Unary in-place self-bootstrapping refreshing the tracked noise budget. -/
  | bootstrap

/-- Computable integer form of `bfvBootstrap_phase_and_noise_le`'s modulus-switching margin for
`q_in = Q` and `∑ l, |s_l| ≤ d * secretBd`. The right-hand side uses `2 * Q * ((p ^ r - 1) / 2)`
so the implication holds for both odd `p` and `p = 2`. -/
@[expose] def bfvBootstrapMarginOk (d Q p e r secretBd B : ℕ) : Bool :=
  decide (2 * (p ^ (e + r) * B + p ^ r * (Q % p ^ e) * (p ^ e - 1)) +
    Q * (1 + d * secretBd) ≤ 2 * Q * ((p ^ r - 1) / 2))

/-- Reset noise budget after bootstrapping: `max freshBd (bfvBootstrapNoise d Q p e r bkBd P)`. -/
@[expose] def bfvBootstrapOutBudget (d Q p e r freshBd bkBd : ℕ) (P : LeveledParams Q) : ℕ :=
  max freshBd (bfvBootstrapNoise d Q p e r bkBd P)

private theorem bfvBootstrapMarginOk_of_le {d Q p e r secretBd B₁ B₂ : ℕ}
    (hle : B₁ ≤ B₂) (hm : bfvBootstrapMarginOk d Q p e r secretBd B₂ = true) :
    bfvBootstrapMarginOk d Q p e r secretBd B₁ = true := by
  simp only [bfvBootstrapMarginOk, decide_eq_true_eq] at hm ⊢
  have hmul : p ^ (e + r) * B₁ ≤ p ^ (e + r) * B₂ := Nat.mul_le_mul_left _ hle
  omega

private theorem hmargin_of_bfvBootstrapMarginOk {d Q p e r secretBd B : ℕ} [NeZero Q]
    {s : Negacyclic ℤ d} (hs : ∀ l : Fin d, |s.coeffs l| ≤ (secretBd : ℤ))
    (hm : bfvBootstrapMarginOk d Q p e r secretBd B = true) :
    (p ^ (e + r) : ℚ) / Q * B +
      ((p ^ r * (Q % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / Q +
      (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ) := by
  simp only [bfvBootstrapMarginOk, decide_eq_true_eq] at hm
  have hQ : (0 : ℚ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hsum : ∑ l : Fin d, |(s.coeffs l : ℚ)| ≤ (d : ℚ) * secretBd :=
    (Finset.sum_le_sum fun l _ =>
      (by exact_mod_cast hs l : |(s.coeffs l : ℚ)| ≤ secretBd)).trans_eq (by simp)
  have hmq : 2 * ((p ^ (e + r) : ℚ) * B + ((p ^ r * (Q % p ^ e) * (p ^ e - 1) : ℕ) : ℚ)) +
      Q * (1 + (d : ℚ) * secretBd) ≤ 2 * Q * (((p ^ r - 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hm
  have hle : 2 * Q * ((p ^ (e + r) : ℚ) / Q * B +
      ((p ^ r * (Q % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / Q +
      (1 + (d : ℚ) * secretBd) / 2) ≤ 2 * Q * (((p ^ r - 1) / 2 : ℕ) : ℚ) := by
    field_simp [hQ.ne']
    linarith
  linarith [le_of_mul_le_mul_left hle (by positivity)]

/-! ### 2. Bootstrapped BFV Scheme and Ideal Simulator -/

/-- Key generation for bootstrapped BFV: reuses `bfvLeveledKeyGen` for `(rlk, autk, s)` and
samples the bootstrapping key `bk : Fin d → Ciphertext d Q` independently via `Probability.PMF.pi`
encrypting `s_j • 1` modulo `p ^ (e + r)` under `castPoly s`. -/
@[expose] noncomputable def bfvBootstrapKeyGen {d Q m : ℕ} [NeZero Q] (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    PMF (KeyPair (BootstrapEvalKeys d Q P.ksLen m) (Negacyclic ℤ d)) :=
  (bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw).bind fun kp =>
    (Probability.PMF.pi fun j : Fin d =>
      (Probability.PMF.uniformOfFintype (Negacyclic (ZMod Q) d)).bind fun a =>
        bkErrLaw.map fun err =>
          encrypt (p ^ (e + r)) (castPoly kp.sk) a err
            ((kp.sk.coeffs j : ZMod (p ^ (e + r))) • 1)).map fun bk =>
      ⟨⟨kp.pk, bk⟩, kp.sk⟩

/-- Budget-gated plaintext semantics for `bfvBootstrapScheme`: delegates `.leveled` gates directly
to `bfvLeveledEvalPlain`, and on `.bootstrap` checks arity `1`, `bfvBootstrapMarginOk`, and
`bfvBudgetOk (p ^ e) Q bootOutBd`, resetting the tracked budget to `bfvBootstrapOutBudget`. -/
@[expose] def bfvBootstrapEvalPlain {d Q m : ℕ} (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (op : BootstrapOp d (p ^ e) m)
    (xs : List (Option (ℕ × Negacyclic (ZMod (p ^ e)) d))) :
    Option (ℕ × Negacyclic (ZMod (p ^ e)) d) :=
  match op with
  | .leveled lop => bfvLeveledEvalPlain P auts freshBd lop xs
  | .bootstrap =>
    match xs with
    | [x] =>
      (bfvEffMsg (p ^ e) Q freshBd x).bind fun (B, msg) =>
        let B_out := bfvBootstrapOutBudget d Q p e r freshBd bkBd P
        if bfvBootstrapMarginOk d Q p e r P.secretBd B && bfvBudgetOk (p ^ e) Q B_out then
          some (B_out, msg)
        else none
    | _ => none

/-- Budget-gated ciphertext evaluation for `bfvBootstrapScheme`: delegates `.leveled` gates
directly to `bfvLeveledEvalCt`, and on `.bootstrap` runs `bfvBootstrap` when the margin and output
noise guards pass. -/
@[expose] noncomputable def bfvBootstrapEvalCt {d Q m : ℕ} (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (pk : BootstrapEvalKeys d Q P.ksLen m)
    (op : BootstrapOp d (p ^ e) m)
    (cs : List (Option (ℕ × Ciphertext d Q))) :
    Option (ℕ × Ciphertext d Q) :=
  match op with
  | .leveled lop => bfvLeveledEvalCt P auts freshBd pk.leveled lop cs
  | .bootstrap =>
    match cs with
    | [some (B, ct)] =>
      let B_out := bfvBootstrapOutBudget d Q p e r freshBd bkBd P
      if bfvBootstrapMarginOk d Q p e r P.secretBd B && bfvBudgetOk (p ^ e) Q B_out then
        some (B_out, bfvBootstrap p e r P pk.leveled.rlk pk.bk ct)
      else none
    | _ => none

/-- Budget-gated single-modulus bootstrapped BFV `ApproxHEScheme`, reusing `bfvLeveledScheme`'s
symmetric-key uniform-mask encryption and deterministic exact decryption. -/
@[expose] noncomputable def bfvBootstrapScheme {d Q m : ℕ} [NeZero Q] (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (ℕ × Negacyclic (ZMod (p ^ e)) d)) (Option (ℕ × Ciphertext d Q))
      (BootstrapEvalKeys d Q P.ksLen m) (Negacyclic ℤ d)
      (BootstrapOp d (p ^ e) m) (Option (Negacyclic (ZMod (p ^ e)) d)) where
  keyGen := bfvBootstrapKeyGen P p e r auts secretLaw rlkErrLaw bkErrLaw autErrLaw
  enc pk := (bfvLeveledScheme (t := p ^ e) P auts freshBd secretLaw errLaw rlkErrLaw
    autErrLaw).enc pk.leveled
  evalPlain := bfvBootstrapEvalPlain P p e r auts freshBd bkBd
  evalCt := bfvBootstrapEvalCt P p e r auts freshBd bkBd
  dec := (bfvLeveledScheme (t := p ^ e) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw).dec

/-- Deterministic plaintext-only `ProbComp` decryption simulator for `bfvBootstrapScheme`,
delegating directly to `bfvLeveledIdealDecComp`. -/
@[expose] def bfvBootstrapIdealDecComp {d Q ksLen m : ℕ} (p e freshBd : ℕ)
    (pk : BootstrapEvalKeys d Q ksLen m)
    (x : Option (ℕ × Negacyclic (ZMod (p ^ e)) d)) :
    ProbComp (Option (Negacyclic (ZMod (p ^ e)) d)) :=
  bfvLeveledIdealDecComp freshBd pk.leveled x

/-! ### 3. Invariants and Evaluation Correctness -/

/-- Well-formedness of bootstrapped BFV evaluation keys: `ValidEvalKeys` for `(pk.leveled, s)`
together with `bkBd`-bounded `PhaseRel` encryptions of `s_j • 1` modulo `p ^ (e + r)`. -/
@[expose] def ValidBootstrapEvalKeys {d Q m : ℕ} (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (bkBd : ℕ)
    (pk : BootstrapEvalKeys d Q P.ksLen m) (s : Negacyclic ℤ d) : Prop :=
  ValidEvalKeys P auts pk.leveled s ∧
    ∃ e_bk : Fin d → Negacyclic ℤ d,
      (∀ j, PhaseRel (p ^ (e + r)) (castPoly s) (pk.bk j)
        (plainLift ((s.coeffs j : ZMod (p ^ (e + r))) •
          (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j)) ∧
      ∀ j k, |(e_bk j).coeffs k| ≤ (bkBd : ℤ)

/-- `IND-CPA^D` state invariant for `bfvBootstrapScheme`: `ValidEvalKeys` holds unconditionally,
the bootstrapping-key invariant is required whenever both
`bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true` and
`bfvBudgetOk (p ^ e) Q bootOutBd = true`, and `ValidPair` holds for every entry's challenge-world
plaintext and ciphertext. -/
@[expose] def ValidBootstrapState {d Q m : ℕ} (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (pk : BootstrapEvalKeys d Q P.ksLen m) (s : Negacyclic ℤ d) (b : Bool)
    (st : INDCPADState (Option (ℕ × Negacyclic (ZMod (p ^ e)) d))
      (Option (ℕ × Ciphertext d Q))) : Prop :=
  ValidEvalKeys P auts pk.leveled s ∧
    (bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      ValidBootstrapEvalKeys P p e r auts bkBd pk s) ∧
    ∀ ent ∈ st.entries, ValidPair freshBd s (if b then ent.msg1 else ent.msg0) ent.ct

private theorem validBootstrapKeys_of_keyGen {d Q m : ℕ} [NeZero Q]
    (P : LeveledParams Q) (p e r : ℕ) [NeZero (p ^ e)]
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    {secretLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d)}
    {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hrlk : ∀ err ∈ rlkErrLaw.support, ∀ i : Fin d, |err.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : ∀ j, ∀ err ∈ (autErrLaw j).support, ∀ i : Fin d, |err.coeffs i| ≤ (P.kskBd : ℤ))
    (hbk : bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      ∀ err ∈ bkErrLaw.support, ∀ i : Fin d, |err.coeffs i| ≤ (bkBd : ℤ))
    {kp : KeyPair (BootstrapEvalKeys d Q P.ksLen m) (Negacyclic ℤ d)}
    (hkp : kp ∈ (bfvBootstrapKeyGen P p e r auts secretLaw rlkErrLaw bkErrLaw autErrLaw).support) :
    ValidEvalKeys P auts kp.pk.leveled kp.sk ∧
      (bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
        bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
        ValidBootstrapEvalKeys P p e r auts bkBd kp.pk kp.sk) := by
  unfold bfvBootstrapKeyGen at hkp
  supp_cases hkp with ⟨kp₀, hkp₀, bk, hbk_m, rfl⟩
  have hlev : ValidEvalKeys P auts kp₀.pk kp₀.sk :=
    ((bfvLeveled_indCPADSmudgingContract (t := p ^ e) P auts 0 secretLaw (PMF.pure 0) rlkErrLaw
      autErrLaw hs (fun _ err herr _ => by
        simp only [PMF.support_pure, Set.mem_singleton_iff] at herr
        subst herr
        simp) hrlk haut).init false kp₀ hkp₀).1
  refine ⟨hlev, fun hm0 hok => ⟨hlev, ?_⟩⟩
  have hall : ∀ j : Fin d, ∃ e_j : Negacyclic ℤ d,
      PhaseRel (p ^ (e + r)) (castPoly kp₀.sk) (bk j)
        (plainLift ((kp₀.sk.coeffs j : ZMod (p ^ (e + r))) •
          (1 : Negacyclic (ZMod (p ^ (e + r))) d))) e_j ∧
      ∀ k : Fin d, |e_j.coeffs k| ≤ (bkBd : ℤ) := fun j => by
    have hj := (Probability.PMF.mem_support_pi_iff _ bk).mp hbk_m j
    supp_cases hj with ⟨a, err, herr, hbj⟩
    exact ⟨err, hbj ▸ phase_encrypt (p ^ (e + r)) _ a err _, hbk hm0 hok err herr⟩
  choose e_bk hph hbd using hall
  exact ⟨e_bk, hph, hbd⟩

private theorem validPair_eval_bootstrap {d Q m : ℕ} [NeZero Q] (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (hp : d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true → p.Prime)
    (hdvd : d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      p ^ (e + r) ∣ Q)
    {pk : BootstrapEvalKeys d Q P.ksLen m} {s : Negacyclic ℤ d}
    (hbk_ok : bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      ValidBootstrapEvalKeys P p e r auts bkBd pk s)
    {xs : List (Option (ℕ × Negacyclic (ZMod (p ^ e)) d))}
    {cs : List (Option (ℕ × Ciphertext d Q))}
    (hpair : List.Forall₂ (ValidPair freshBd s) xs cs) :
    ValidPair freshBd s (bfvBootstrapEvalPlain P p e r auts freshBd bkBd .bootstrap xs)
      (bfvBootstrapEvalCt P p e r auts freshBd bkBd pk .bootstrap cs) := by
  cases hpair with
  | nil => simp [bfvBootstrapEvalPlain, bfvBootstrapEvalCt, ValidPair, ValidTag, bfvEffMsg]
  | @cons x c _ _ hxc hrest =>
    cases hrest with
    | cons _ _ => simp [bfvBootstrapEvalPlain, bfvBootstrapEvalCt, ValidPair, ValidTag, bfvEffMsg]
    | nil =>
      rcases hxc with ⟨htag, hv⟩
      cases hx : bfvEffMsg (p ^ e) Q freshBd x <;> cases hc : c
      · dsimp only [bfvBootstrapEvalPlain, bfvBootstrapEvalCt, ValidPair, ValidTag]
        rw [hx]
        simp [bfvEffMsg]
      · simp [ValidTag, hx, hc] at htag
      · simp [ValidTag, hx, hc] at htag
      · rename_i xm cm
        rcases xm with ⟨B, msg⟩
        rcases cm with ⟨Bc, ct⟩
        simp only [ValidTag, hx, hc] at htag hv
        rcases htag with ⟨hBeq, hf, _⟩
        rw [hBeq] at *
        set B_out := bfvBootstrapOutBudget d Q p e r freshBd bkBd P
        cases hcond : bfvBootstrapMarginOk d Q p e r P.secretBd B && bfvBudgetOk (p ^ e) Q B_out
        · dsimp only [bfvBootstrapEvalPlain, bfvBootstrapEvalCt, ValidPair, ValidTag]
          rw [hx]
          dsimp only [Option.bind_some]
          rw [hcond]
          simp [bfvEffMsg]
        · rw [Bool.and_eq_true] at hcond
          rcases hcond with ⟨hm, hok_out⟩
          have hm0 := bfvBootstrapMarginOk_of_le hf hm
          have hres : ∃ v_out : Negacyclic ℤ d,
              PhaseRel (p ^ e) (castPoly s) (bfvBootstrap p e r P pk.leveled.rlk pk.bk ct)
                (plainLift msg) v_out ∧
              ∀ k : Fin d, |v_out.coeffs k| ≤ (bfvBootstrapNoise d Q p e r bkBd P : ℤ) := by
            by_cases hd : d = 0
            · subst hd
              exact ⟨0, by simp [PhaseRel, Negacyclic.ext_iff, funext_iff], fun k => k.elim0⟩
            · obtain ⟨⟨e_rlk, _, hkeys⟩, ⟨e_bk, hbk, he_bk⟩⟩ := hbk_ok hm0 hok_out
              obtain ⟨v_in, hph_in, hv_in⟩ := hv
              exact bfvBootstrap_phase_and_noise_le (NeZero.pos Q)
                (hp hd hm0 hok_out) (hdvd hd hm0 hok_out) P s s pk.leveled.rlk e_rlk
                hkeys.secret_le hkeys.rlk_isKSK hkeys.rlk_err_le pk.bk e_bk hbk he_bk ct msg v_in
                hph_in hv_in (hmargin_of_bfvBootstrapMarginOk hkeys.secret_le hm)
          obtain ⟨v_out, hph_out, hv_out⟩ := hres
          have hf_out : freshBd ≤ B_out := le_max_left _ _
          have heff_out : bfvEffMsg (p ^ e) Q freshBd (some (B_out, msg)) = some (B_out, msg) := by
            simp [bfvEffMsg, bfvEffectiveBudget, Nat.max_eq_left hf_out, hok_out]
          have hpl : bfvBootstrapEvalPlain P p e r auts freshBd bkBd .bootstrap [x] =
              some (B_out, msg) := by
            dsimp only [bfvBootstrapEvalPlain]
            rw [hx]
            simp [B_out, hm, hok_out]
          have hct : bfvBootstrapEvalCt P p e r auts freshBd bkBd pk .bootstrap [some (B, ct)] =
              some (B_out, bfvBootstrap p e r P pk.leveled.rlk pk.bk ct) := by
            simp [bfvBootstrapEvalCt, B_out, hm, hok_out]
          rw [hpl, hct]
          refine ⟨by simp [ValidTag, heff_out, hf_out, hok_out], ?_⟩
          simp only [heff_out]
          exact ⟨v_out, hph_out,
            fun k => (hv_out k).trans (by exact_mod_cast le_max_right freshBd _)⟩

/-- Every operation in `BootstrapOp` preserves `ValidPair`: `.leveled` delegates directly to
`BFV.validPair_eval`, and `.bootstrap` invokes `bfvBootstrap_phase_and_noise_le` whenever
`d ≠ 0`, `bfvBootstrapMarginOk ... freshBd = true`, and the output budget passes `bfvBudgetOk`. -/
theorem validBootstrapPair_eval {d Q m : ℕ} [NeZero Q] (P : LeveledParams Q)
    (p e r : ℕ) [NeZero (p ^ e)] (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (freshBd bkBd : ℕ)
    (hp : d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true → p.Prime)
    (hdvd : d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      p ^ (e + r) ∣ Q)
    {pk : BootstrapEvalKeys d Q P.ksLen m} {s : Negacyclic ℤ d}
    (hlev : ValidEvalKeys P auts pk.leveled s)
    (hbk_ok : bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      ValidBootstrapEvalKeys P p e r auts bkBd pk s)
    (op : BootstrapOp d (p ^ e) m)
    {xs : List (Option (ℕ × Negacyclic (ZMod (p ^ e)) d))}
    {cs : List (Option (ℕ × Ciphertext d Q))}
    (hpair : List.Forall₂ (ValidPair freshBd s) xs cs) :
    ValidPair freshBd s (bfvBootstrapEvalPlain P p e r auts freshBd bkBd op xs)
      (bfvBootstrapEvalCt P p e r auts freshBd bkBd pk op cs) := by
  cases op with
  | leveled lop => exact validPair_eval P auts freshBd hlev lop hpair
  | bootstrap => exact validPair_eval_bootstrap P p e r auts freshBd bkBd hp hdvd hbk_ok hpair

private theorem validTag_eval_bootstrapOp {d Q m : ℕ} (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (freshBd bkBd : ℕ) (pk : BootstrapEvalKeys d Q P.ksLen m) (op : BootstrapOp d (p ^ e) m)
    {xs : List (Option (ℕ × Negacyclic (ZMod (p ^ e)) d))}
    {cs : List (Option (ℕ × Ciphertext d Q))}
    (hpair : List.Forall₂ (ValidTag freshBd) xs cs) :
    ValidTag freshBd (bfvBootstrapEvalPlain P p e r auts freshBd bkBd op xs)
      (bfvBootstrapEvalCt P p e r auts freshBd bkBd pk op cs) := by
  cases op with
  | leveled lop => exact validTag_eval P auts freshBd pk.leveled lop hpair
  | bootstrap =>
    match hpair with
    | .cons (a := x) (b := c) hxc .nil =>
      cases hx : bfvEffMsg (p ^ e) Q freshBd x <;> cases c
      · dsimp only [bfvBootstrapEvalPlain, bfvBootstrapEvalCt]
        rw [hx]
        simp [ValidTag, bfvEffMsg]
      · simp [ValidTag, hx] at hxc
      · simp [ValidTag, hx] at hxc
      · rename_i xm cm
        rcases xm with ⟨B, msg⟩
        rcases cm with ⟨Bc, ct⟩
        simp only [ValidTag, hx] at hxc
        rw [hxc.1]
        set B_out := bfvBootstrapOutBudget d Q p e r freshBd bkBd P
        by_cases hc : bfvBootstrapMarginOk d Q p e r P.secretBd B = true ∧
            bfvBudgetOk (p ^ e) Q B_out = true
        · have hf : freshBd ≤ B_out := le_max_left _ _
          have he : bfvEffMsg (p ^ e) Q freshBd (some (B_out, msg)) = some (B_out, msg) := by
            simp [bfvEffMsg, bfvEffectiveBudget, Nat.max_eq_left hf, hc.2]
          simp [bfvBootstrapEvalPlain, bfvBootstrapEvalCt, ValidTag, hx, B_out, hc.1, hc.2, he, hf]
        · dsimp only [bfvBootstrapEvalPlain, bfvBootstrapEvalCt]
          rw [hx]
          simp [ValidTag, bfvEffMsg, Bool.and_eq_true, B_out, hc]
    | .nil | .cons _ (.cons _ _) =>
      simp [bfvBootstrapEvalPlain, bfvBootstrapEvalCt, ValidTag, bfvEffMsg]

/-! ### 4. Zero-Slack IND-CPA^D = IND-CPA Equivalence -/

private theorem forall₂_entries {M Ct : Type} {R : M → Ct → Prop} {b : Bool}
    {list es : List (INDCPADEntry M Ct)} {idxs : List ℕ}
    (hmap : idxs.mapM (fun i => list[i]?) = some es)
    (hall : ∀ ent ∈ list, R (if b then ent.msg1 else ent.msg0) ent.ct) :
    List.Forall₂ R (es.map fun e' => if b then e'.msg1 else e'.msg0) (es.map INDCPADEntry.ct) :=
  List.forall₂_iff_get.mpr ⟨by simp, fun i hi₁ _ => by
    have hi : i < es.length := by simpa using hi₁
    simpa using hall es[i] (mem_of_mapM_getElem? hmap es[i] (List.getElem_mem hi))⟩

/-- Zero-slack (`δ = 0`) `INDCPADSmudgingContract` for `bfvBootstrapScheme`: `herr` is guarded on
`bfvBudgetOk (p ^ e) Q freshBd = true`, `hbk` is guarded on
`bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true` and
`bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget ...) = true`, and `hp` and `hdvd` are additionally
guarded on `d ≠ 0`. -/
theorem bfvBootstrap_indCPADSmudgingContract {d Q m : ℕ} [NeZero Q]
    (P : LeveledParams Q) (p e r : ℕ) [NeZero (p ^ e)]
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hp : d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true → p.Prime)
    (hdvd : d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      p ^ (e + r) ∣ Q)
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : bfvBudgetOk (p ^ e) Q freshBd = true →
      ∀ err ∈ errLaw.support, ∀ i : Fin d, |err.coeffs i| ≤ (freshBd : ℤ))
    (hrlk : ∀ err ∈ rlkErrLaw.support, ∀ i : Fin d, |err.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : ∀ j, ∀ err ∈ (autErrLaw j).support, ∀ i : Fin d, |err.coeffs i| ≤ (P.kskBd : ℤ))
    (hbk : bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      ∀ err ∈ bkErrLaw.support, ∀ i : Fin d, |err.coeffs i| ≤ (bkBd : ℤ)) :
    INDCPADSmudgingContract
      (bfvBootstrapScheme P p e r auts freshBd bkBd secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw)
      (fun pk x => (bfvBootstrapIdealDecComp p e freshBd pk x).eval)
      (ValidBootstrapState P p e r auts freshBd bkBd) 0 where
  init _ _ hkp := by
    obtain ⟨hlev, hbk_ok⟩ := validBootstrapKeys_of_keyGen P p e r auts freshBd bkBd hs hrlk haut
      hbk hkp
    exact ⟨hlev, hbk_ok, fun _ h => by simp at h⟩
  enc b kp _ st m₀ m₁ ct hst hct := by
    refine ⟨hst.1, hst.2.1, fun ent hent => ?_⟩
    rcases List.mem_append.mp hent with hent | hent
    · exact hst.2.2 ent hent
    · rw [List.mem_singleton.mp hent]
      exact validPair_enc (secretLaw := secretLaw) (rlkErrLaw := rlkErrLaw) (autErrLaw := autErrLaw)
        P auts freshBd herr kp.pk.leveled kp.sk _ hct
  eval b kp _ st op idxs es hst hmap := by
    refine ⟨hst.1, hst.2.1, fun ent hent => ?_⟩
    rcases List.mem_append.mp hent with hent | hent
    · exact hst.2.2 ent hent
    · rw [List.mem_singleton.mp hent]
      have hres := validBootstrapPair_eval P p e r auts freshBd bkBd hp hdvd hst.1 hst.2.1 op
        (forall₂_entries hmap hst.2.2)
      cases b <;> simpa [bfvBootstrapScheme] using hres
  dec b kp hkp st idx ent hst hget heq := by
    unfold bfvBootstrapScheme bfvBootstrapKeyGen at hkp
    supp_cases hkp with ⟨kp₀, hkp₀, _, _, rfl⟩
    exact (bfvLeveled_indCPADSmudgingContract (t := p ^ e) P auts freshBd secretLaw errLaw
      rlkErrLaw autErrLaw hs herr hrlk haut).dec b kp₀ hkp₀ st idx ent ⟨hst.1, hst.2.2⟩ hget heq

private theorem bfvBootstrap_tagContract {d Q m : ℕ} [NeZero Q]
    (P : LeveledParams Q) (p e r : ℕ)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hdeg : p ^ e = 1 ∨ bfvBudgetOk (p ^ e) Q freshBd = false) :
    INDCPADSmudgingContract
      (bfvBootstrapScheme P p e r auts freshBd bkBd secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw)
      (fun pk x => (bfvBootstrapIdealDecComp p e freshBd pk x).eval)
      (fun _ _ b st => ∀ ent ∈ st.entries, ValidTag freshBd (if b then ent.msg1 else ent.msg0)
        ent.ct) 0 where
  init _ _ _ _ h := by simp at h
  enc b kp _ _ _ _ _ hst hct ent hent := by
    rcases List.mem_append.mp hent with h | h
    · exact hst ent h
    · exact (List.mem_singleton.mp h) ▸ validTag_enc (secretLaw := secretLaw)
        (rlkErrLaw := rlkErrLaw) (autErrLaw := autErrLaw) P auts freshBd kp.pk.leveled kp.sk _ hct
  eval b kp _ _ op _ es hst hmap ent hent := by
    rcases List.mem_append.mp hent with h | h
    · exact hst ent h
    · rw [List.mem_singleton.mp h]
      cases b <;> simpa only [bfvBootstrapScheme, ↓reduceIte, Bool.false_eq_true, List.map_map,
        Function.comp_def] using validTag_eval_bootstrapOp P p e r auts freshBd bkBd kp.pk op
          (forall₂_entries hmap hst)
  dec b kp hkp st idx ent hst hget heq := by
    unfold bfvBootstrapScheme bfvBootstrapKeyGen at hkp
    supp_cases hkp with ⟨kp₀, hkp₀, _, _, rfl⟩
    exact (bfvLeveled_tagContract (t := p ^ e) P auts freshBd secretLaw errLaw rlkErrLaw
      autErrLaw (fun _ => hdeg)).dec b kp₀ hkp₀ st idx ent hst hget heq

/-- Exact unbounded-depth zero-slack `IND-CPA^D = IND-CPA` game equivalence for
`bfvBootstrapScheme`: for every (even unbounded) adversary `A` and challenge bit `b`, the real
`IND-CPA^D` game coincides identically with the passive `IND-CPA` game of `toPassiveAdversary`. -/
theorem indCPADRealGame_bfvBootstrap_eq_indCPAGame {d Q m : ℕ} [NeZero Q]
    (P : LeveledParams Q) (p e r : ℕ) [NeZero (p ^ e)]
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : p ^ e ≠ 1 → bfvBudgetOk (p ^ e) Q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (hp : p ^ e ≠ 1 → d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true → p.Prime)
    (hdvd : p ^ e ≠ 1 → d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
        p ^ (e + r) ∣ Q)
    (hbk : p ^ e ≠ 1 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      ∀ err ∈ bkErrLaw.support, ∀ i : Fin d, |err.coeffs i| ≤ (bkBd : ℤ))
    (b : Bool)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod (p ^ e)) d))
      (Option (ℕ × Ciphertext d Q)) (BootstrapEvalKeys d Q P.ksLen m)
      (BootstrapOp d (p ^ e) m) (Option (Negacyclic (ZMod (p ^ e)) d))) :
    let S := bfvBootstrapScheme P p e r auts freshBd bkBd secretLaw errLaw rlkErrLaw bkErrLaw
      autErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary S.evalPlain (bfvBootstrapIdealDecComp p e freshBd) A) := by
  intro S
  refine (?_ : indCPADRealGame S b A =
      indCPADSimGame S (fun pk x => (bfvBootstrapIdealDecComp p e freshBd pk x).eval) b A).trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary S (bfvBootstrapIdealDecComp p e freshBd) b A)
  by_cases ht1 : p ^ e = 1
  · exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
      (bfvBootstrap_tagContract P p e r auts freshBd bkBd secretLaw errLaw rlkErrLaw bkErrLaw
        autErrLaw (.inl ht1)) A
  · cases hok : bfvBudgetOk (p ^ e) Q freshBd with
    | false =>
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bfvBootstrap_tagContract P p e r auts freshBd bkBd secretLaw errLaw rlkErrLaw bkErrLaw
          autErrLaw (.inr hok)) A
    | true =>
      have hbd := hb ht1 hok
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bfvBootstrap_indCPADSmudgingContract P p e r auts freshBd bkBd secretLaw errLaw rlkErrLaw
          bkErrLaw autErrLaw (hp ht1) (hdvd ht1) hbd.secret_le (fun _ => hbd.err_le) hbd.rlk_le
          hbd.aut_le (hbk ht1)) A

/-- Exact two-world distinguishing advantage equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvBootstrapScheme`. -/
theorem indCPADAdvantage_bfvBootstrap_eq_indCPAAdvantage {d Q m : ℕ} [NeZero Q]
    (P : LeveledParams Q) (p e r : ℕ) [NeZero (p ^ e)]
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : p ^ e ≠ 1 → bfvBudgetOk (p ^ e) Q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (hp : p ^ e ≠ 1 → d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true → p.Prime)
    (hdvd : p ^ e ≠ 1 → d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
        p ^ (e + r) ∣ Q)
    (hbk : p ^ e ≠ 1 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      ∀ err ∈ bkErrLaw.support, ∀ i : Fin d, |err.coeffs i| ≤ (bkBd : ℤ))
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod (p ^ e)) d))
      (Option (ℕ × Ciphertext d Q)) (BootstrapEvalKeys d Q P.ksLen m)
      (BootstrapOp d (p ^ e) m) (Option (Negacyclic (ZMod (p ^ e)) d))) :
    let S := bfvBootstrapScheme P p e r auts freshBd bkBd secretLaw errLaw rlkErrLaw bkErrLaw
      autErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S
        (toPassiveAdversary S.evalPlain (bfvBootstrapIdealDecComp p e freshBd) A) := by
  intro S
  unfold indCPADAdvantage indCPAAdvantage
  congr 1 <;>
    exact indCPADRealGame_bfvBootstrap_eq_indCPAGame P p e r auts freshBd bkBd secretLaw errLaw
      rlkErrLaw bkErrLaw autErrLaw hb hp hdvd hbk _ A

/-- Exact single-world random-bit guessing-game equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvBootstrapScheme`. -/
theorem indCPADGuessGame_bfvBootstrap_eq_indCPAGuessGame {d Q m : ℕ} [NeZero Q]
    (P : LeveledParams Q) (p e r : ℕ) [NeZero (p ^ e)]
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd bkBd : ℕ)
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : p ^ e ≠ 1 → bfvBudgetOk (p ^ e) Q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (hp : p ^ e ≠ 1 → d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true → p.Prime)
    (hdvd : p ^ e ≠ 1 → d ≠ 0 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
        p ^ (e + r) ∣ Q)
    (hbk : p ^ e ≠ 1 → bfvBootstrapMarginOk d Q p e r P.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (bfvBootstrapOutBudget d Q p e r freshBd bkBd P) = true →
      ∀ err ∈ bkErrLaw.support, ∀ i : Fin d, |err.coeffs i| ≤ (bkBd : ℤ))
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod (p ^ e)) d))
      (Option (ℕ × Ciphertext d Q)) (BootstrapEvalKeys d Q P.ksLen m)
      (BootstrapOp d (p ^ e) m) (Option (Negacyclic (ZMod (p ^ e)) d))) :
    let S := bfvBootstrapScheme P p e r auts freshBd bkBd secretLaw errLaw rlkErrLaw bkErrLaw
      autErrLaw
    indCPADGuessGame S A =
      indCPAGuessGame S
        (toPassiveAdversary S.evalPlain (bfvBootstrapIdealDecComp p e freshBd) A) := by
  intro S
  unfold indCPADGuessGame indCPAGuessGame
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [indCPADRealGame_bfvBootstrap_eq_indCPAGame P p e r auts freshBd bkBd secretLaw errLaw
    rlkErrLaw bkErrLaw autErrLaw hb hp hdvd hbk]

/-! ### 5. Necessity: Lifting Unguarded Leveled Attacks to Exact `Adv = 1` -/

/-- Unguarded bootstrapped BFV `ApproxHEScheme`: identical key generation, uniform-mask encryption,
and exact decryption to `bfvBootstrapScheme`, without noise-budget or margin gating (returning `0`
or `⟨0, 0⟩` on invalid-arity `Eval` calls). -/
@[expose] noncomputable def bfvBootstrapUnguardedScheme {d Q m : ℕ} [NeZero Q] (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic (ZMod (p ^ e)) d) (Ciphertext d Q)
      (BootstrapEvalKeys d Q P.ksLen m) (Negacyclic ℤ d)
      (BootstrapOp d (p ^ e) m) (Negacyclic (ZMod (p ^ e)) d) where
  keyGen := bfvBootstrapKeyGen P p e r auts secretLaw rlkErrLaw bkErrLaw autErrLaw
  enc pk := (bfvUnguardedScheme (t := p ^ e) P auts secretLaw errLaw rlkErrLaw
    autErrLaw).enc pk.leveled
  evalPlain op xs :=
    match op with
    | .leveled lop => (bfvUnguardedScheme (t := p ^ e) P auts secretLaw errLaw rlkErrLaw
        autErrLaw).evalPlain lop xs
    | .bootstrap =>
      match xs with
      | [x] => x
      | _ => 0
  evalCt pk op cs :=
    match op with
    | .leveled lop => (bfvUnguardedScheme (t := p ^ e) P auts secretLaw errLaw rlkErrLaw
        autErrLaw).evalCt pk.leveled lop cs
    | .bootstrap =>
      match cs with
      | [ct] => bfvBootstrap p e r P pk.leveled.rlk pk.bk ct
      | _ => ⟨0, 0⟩
  dec := (bfvUnguardedScheme (t := p ^ e) P auts secretLaw errLaw rlkErrLaw autErrLaw).dec

/-- Lift any leveled `INDCPADAdversary` to `BootstrapOp` by mapping `Eval op idxs` to
`Eval (.leveled op) idxs` and passing `pk.leveled`. -/
@[expose] def liftLeveledAdv {d t Q ksLen m : ℕ}
    (A : INDCPADAdversary (Negacyclic (ZMod t) d) (Ciphertext d Q)
      (LeveledEvalKeys d Q ksLen m) (CircuitOp d t m) (Negacyclic (ZMod t) d)) :
    INDCPADAdversary (Negacyclic (ZMod t) d) (Ciphertext d Q)
      (BootstrapEvalKeys d Q ksLen m) (BootstrapOp d t m) (Negacyclic (ZMod t) d) :=
  fun pk =>
    ProbOracleComp.simulate
      (fun q => match q with
        | .enc m₀ m₁ => ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
        | .eval op idxs => ProbOracleComp.query (INDCPADQuery.eval (.leveled op) idxs)
        | .dec idx => ProbOracleComp.query (INDCPADQuery.dec idx))
      (A pk.leveled)

/-- Lifting a leveled adversary preserves its exact decryption-query bound `q_D`. -/
theorem decQueryBounded_liftLeveledAdv {d t Q ksLen m qD : ℕ}
    {A : INDCPADAdversary (Negacyclic (ZMod t) d) (Ciphertext d Q)
      (LeveledEvalKeys d Q ksLen m) (CircuitOp d t m) (Negacyclic (ZMod t) d)}
    (hA : DecQueryBounded A qD) : DecQueryBounded (liftLeveledAdv A) qD := by
  intro pk
  refine ProbOracleComp.isCostBounded_simulate (cost := decQueryCost) (cost' := decQueryCost)
    (fun q => ?_) (hA pk.leveled)
  cases q <;> exact OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) decQueryCost) _

private theorem runWith_liftLeveled_eq {d Q m : ℕ} [NeZero Q] (P : LeveledParams Q)
    (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (pk : BootstrapEvalKeys d Q P.ksLen m) (sk : Negacyclic ℤ d) (b : Bool)
    (prog : ProbOracleComp (indCPADSpec (Negacyclic (ZMod (p ^ e)) d) (Ciphertext d Q)
      (CircuitOp d (p ^ e) m) (Negacyclic (ZMod (p ^ e)) d)) Bool)
    (st : INDCPADState (Negacyclic (ZMod (p ^ e)) d) (Ciphertext d Q)) :
    ProbOracleComp.runWith
      (indCPADOracle
        (bfvBootstrapUnguardedScheme P p e r auts secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw)
        pk sk b)
      (liftLeveledAdv (fun _ => prog) pk) st =
    ProbOracleComp.runWith
      (indCPADOracle
        (bfvUnguardedScheme (t := p ^ e) P auts secretLaw errLaw rlkErrLaw autErrLaw)
        pk.leveled sk b) prog st := by
  dsimp only [liftLeveledAdv]
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext q st'
  cases q <;> simp [ProbOracleComp.runWith_query, indCPADOracle, bfvBootstrapUnguardedScheme]

/-- Running `liftLeveledAdv A` against `bfvBootstrapUnguardedScheme` produces the exact same
`indCPADRealGame` law as running `A` against `bfvUnguardedScheme`. -/
theorem indCPADRealGame_bfvBootstrapUnguarded_liftLeveledAdv {d Q m : ℕ} [NeZero Q]
    (P : LeveledParams Q) (p e r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (b : Bool)
    (A : INDCPADAdversary (Negacyclic (ZMod (p ^ e)) d) (Ciphertext d Q)
      (LeveledEvalKeys d Q P.ksLen m) (CircuitOp d (p ^ e) m) (Negacyclic (ZMod (p ^ e)) d)) :
    indCPADRealGame
      (bfvBootstrapUnguardedScheme P p e r auts secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw) b
      (liftLeveledAdv A) =
    indCPADRealGame
      (bfvUnguardedScheme (t := p ^ e) P auts secretLaw errLaw rlkErrLaw autErrLaw) b A := by
  let U := bfvBootstrapUnguardedScheme P p e r auts secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw
  let UL := bfvUnguardedScheme (t := p ^ e) P auts secretLaw errLaw rlkErrLaw autErrLaw
  unfold indCPADRealGame
  have hkgU : U.keyGen = bfvBootstrapKeyGen P p e r auts secretLaw rlkErrLaw bkErrLaw autErrLaw :=
    rfl
  have hkgUL : UL.keyGen = bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw := rfl
  change (U.keyGen.bind _) = (UL.keyGen.bind _)
  rw [hkgU, hkgUL, bfvBootstrapKeyGen]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun kp => ?_)
  drop_uniform with bk
  exact congrArg (PMF.map Prod.fst)
    (runWith_liftLeveled_eq P p e r auts secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw
      ⟨kp.pk, bk⟩ kp.sk b (A kp.pk) ⟨[]⟩)

/-- Necessity: removing the budget gate breaks `IND-CPA^D` on `bfvBootstrapUnguardedScheme` with
exact advantage `1` in `1` decryption query (at `p = 2, e = 1`), delegating directly to
`indCPADAdvantage_bfvUnguarded_eq_one`. -/
theorem indCPADAdvantage_bfvBootstrapUnguarded_eq_one {d Q m : ℕ} [NeZero Q] (hd : 0 < d)
    (P : LeveledParams Q) (r : ℕ) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (he : ∀ err ∈ errLaw.support,
      ZMod.modulusSwitch 2 ((2 * err.coeffs ⟨0, hd⟩ : ℤ) : ZMod Q) = 0 ∧
      ZMod.modulusSwitch 2 ((2 * (delta Q 2 : ℤ) + 2 * err.coeffs ⟨0, hd⟩ : ℤ) : ZMod Q) = 1) :
    indCPADAdvantage
      (bfvBootstrapUnguardedScheme P 2 1 r auts secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw)
      (liftLeveledAdv (bfvAddWrapAttackAdv hd)) = 1 := by
  have heq : indCPADAdvantage
      (bfvBootstrapUnguardedScheme P 2 1 r auts secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw)
      (liftLeveledAdv (bfvAddWrapAttackAdv hd)) =
    indCPADAdvantage
      (bfvUnguardedScheme (t := 2) P auts secretLaw errLaw rlkErrLaw autErrLaw)
      (bfvAddWrapAttackAdv hd) := by
    unfold indCPADAdvantage
    congr 1 <;>
      exact indCPADRealGame_bfvBootstrapUnguarded_liftLeveledAdv P 2 1 r auts secretLaw errLaw
        rlkErrLaw bkErrLaw autErrLaw _ (bfvAddWrapAttackAdv hd)
  exact heq.trans (indCPADAdvantage_bfvUnguarded_eq_one hd P auts secretLaw errLaw rlkErrLaw
    autErrLaw he)

/-! ### 6. Concrete Non-Degenerate Witnesses -/

private def witBootAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} :=
  fun _ => ⟨3, by decide, by decide⟩

private def witQ0 : ℕ := 2 ^ 1024

private theorem witBoot_of_bounds (Q : ℕ) [NeZero Q] (hdec_Q : Q ≤ 2 ^ (256 * 4))
    (hdvd : 2 ^ (1 + 3) ∣ Q)
    (hok_boot : bfvBudgetOk 2 Q (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩) = true)
    (hok_B1 : bfvBudgetOk 2 Q (mulNoise 2 2 Q 4 256 1 1
      (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩)
      (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩)) = true)
    (hlt : bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩ <
      mulNoise 2 2 Q 4 256 1 1
        (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩)
        (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩))
    (hm_B1 : bfvBootstrapMarginOk 2 Q 2 1 3 1 (mulNoise 2 2 Q 4 256 1 1
      (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩)
      (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩)) = true)
    (hm_1 : bfvBootstrapMarginOk 2 Q 2 1 3 1 1 = true)
    (hok_B2 : bfvBudgetOk 2 Q (mulNoise 2 2 Q 4 256 1 1
      (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩) 1) = true)
    (hle_B2 : 1 ≤ mulNoise 2 2 Q 4 256 1 1
      (bfvBootstrapOutBudget 2 Q 2 1 3 1 1 ⟨4, 256, 1, 1, hdec_Q⟩) 1) :
    let P : LeveledParams Q := ⟨4, 256, 1, 1, hdec_Q⟩
    let bootOutBd := bfvBootstrapOutBudget 2 Q 2 1 3 1 1 P
    let B₁ := mulNoise 2 2 Q 4 256 1 1 bootOutBd bootOutBd
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let e₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let e₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, -1]
    let er : Fin 256 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![-1, 1]
    let ar : Fin 256 → Negacyclic (ZMod Q) 2 :=
      fun j => castPoly (Negacyclic.ofCoeffs ![(j.val + 5 : ℤ), 7])
    let aa : Fin 256 → Negacyclic (ZMod Q) 2 :=
      fun j => castPoly (Negacyclic.ofCoeffs ![(11 : ℤ), j.val + 3])
    let rlk := kskEncrypt 4 (castPoly s) (castPoly s ^ 2) ar er
    let autk : Fin 1 → KeySwitchKey 2 Q 256 :=
      fun _ => kskEncrypt 4 (castPoly s) (galoisAutomorph 3 (by decide) (castPoly s)) aa er
    let bk : Fin 2 → Ciphertext 2 Q :=
      fun j => encrypt 16 (castPoly s) (castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])) e₁
        ((s.coeffs j : ZMod 16) • 1)
    let pk : BootstrapEvalKeys 2 Q 256 1 := ⟨⟨rlk, autk⟩, bk⟩
    let m₁ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![0, 1]
    let c₁ := encrypt 2 (castPoly (q := Q) s) (castPoly (Negacyclic.ofCoeffs ![(67 : ℤ), 89]))
      e₁ m₁
    let c₂ := encrypt 2 (castPoly (q := Q) s) (castPoly (Negacyclic.ofCoeffs ![(101 : ℤ), 131]))
      e₂ m₂
    let S := bfvBootstrapScheme P 2 1 3 witBootAuts 1 1
      (PMF.pure s) (PMF.pure e₁) (PMF.pure (er 0)) (PMF.pure e₁) (fun _ => PMF.pure (er 0))
    let xB₁ := bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1 .bootstrap [some (1, m₁)]
    let xB₂ := bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1 .bootstrap [some (1, m₂)]
    let xM₁ := bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1 (.leveled (.arith .mul)) [xB₁, xB₂]
    let xB₃ := bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1 .bootstrap [xM₁]
    let cB₁ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk .bootstrap [some (1, c₁)]
    let cB₂ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk .bootstrap [some (1, c₂)]
    let cM₁ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk (.leveled (.arith .mul)) [cB₁, cB₂]
    let cB₃ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk .bootstrap [cM₁]
    let cM₂ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk (.leveled (.arith .mul))
      [cB₃, some (1, c₂)]
    let mOut := m₁ * m₂ * m₂
    bootOutBd < B₁ ∧ xM₁ = some (B₁, m₁ * m₂) ∧ xB₃ = some (bootOutBd, m₁ * m₂) ∧
      mOut ≠ 0 ∧ S.dec s cM₂ = PMF.pure (some mOut) ∧
      ∀ A, indCPADAdvantage S A =
        indCPAAdvantage S
          (toPassiveAdversary S.evalPlain (bfvBootstrapIdealDecComp 2 1 1) A) := by
  intro P bootOutBd B₁ s e₁ e₂ er ar aa rlk autk bk pk m₁ m₂ c₁ c₂ S xB₁ xB₂ xM₁ xB₃
    cB₁ cB₂ cM₁ cB₃ cM₂ mOut
  have hs : ∀ i : Fin 2, |s.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₁ : ∀ i : Fin 2, |e₁.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₂ : ∀ i : Fin 2, |e₂.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have her : ∀ j i, |(er j).coeffs i| ≤ (1 : ℤ) := fun _ i => by fin_cases i <;> decide
  have hlev : ValidEvalKeys P witBootAuts pk.leveled s :=
    ⟨er, fun _ => er, ⟨hs, isKSK_kskEncrypt 4 _ _ ar er, her,
      fun _ => isKSK_kskEncrypt 4 _ _ aa er, fun _ => her⟩⟩
  have hbk_v : ValidBootstrapEvalKeys P 2 1 3 witBootAuts 1 pk s :=
    ⟨hlev, fun _ => e₁, fun j => phase_encrypt 16 _ _ e₁ _, fun _ => he₁⟩
  have hle_b0 : 1 ≤ bootOutBd := le_max_left _ _
  have hle_B1 : 1 ≤ B₁ := hle_b0.trans hlt.le
  have h1_ok : bfvBudgetOk 2 Q 1 = true := bfvBudgetOk_of_le hle_b0 hok_boot
  have heff : ∀ m : Negacyclic (ZMod 2) 2,
      bfvEffMsg 2 Q 1 (some (1, m)) = some (1, m) := fun m => by
    simp [bfvEffMsg, bfvEffectiveBudget, h1_ok]
  have hmk : ∀ (a : Negacyclic (ZMod Q) 2) (e : Negacyclic ℤ 2) (m : Negacyclic (ZMod 2) 2),
      (∀ i : Fin 2, |e.coeffs i| ≤ (1 : ℤ)) →
      ValidPair (q := Q) 1 s (some (1, m)) (some (1, encrypt 2 (castPoly s) a e m)) :=
    fun a e m he => ⟨by simp [ValidTag, heff m, h1_ok], by
      rw [heff m]
      exact ⟨e, phase_encrypt 2 _ a e m, he⟩⟩
  have hp₂ := hmk (castPoly (Negacyclic.ofCoeffs ![(101 : ℤ), 131])) e₂ m₂ he₂
  have hStep := validBootstrapPair_eval P 2 1 3 witBootAuts 1 1 (fun _ _ _ => Nat.prime_two)
    (fun _ _ _ => hdvd) hlev (fun _ _ => hbk_v)
  have hpM₁ := hStep (.leveled (.arith .mul)) (.cons (hStep .bootstrap (.cons
    (hmk (castPoly (Negacyclic.ofCoeffs ![(67 : ℤ), 89])) e₁ m₁ he₁) .nil))
    (.cons (hStep .bootstrap (.cons hp₂ .nil)) .nil))
  have hpM₂ := hStep (.leveled (.arith .mul))
    (.cons (hStep .bootstrap (.cons hpM₁ .nil)) (.cons hp₂ .nil))
  have hxM₁ : xM₁ = some (B₁, m₁ * m₂) := by
    simp [xM₁, xB₁, xB₂, bfvBootstrapEvalPlain, bfvLeveledEvalPlain, plainInterpretation,
      Cslib.Circuits.arithInterpretation, bfvEffMsg, bfvEffectiveBudget, bfvStepBudget,
      bfvRawBudget, noiseInterpretation, h1_ok, Nat.max_eq_left hle_b0, Nat.max_eq_left hle_B1,
      hm_1, hok_boot, hok_B1, B₁, bootOutBd, P]
  have hxB₃ : xB₃ = some (bootOutBd, m₁ * m₂) := by
    simp [xB₃, hxM₁, bfvBootstrapEvalPlain, bfvEffMsg, bfvEffectiveBudget,
      Nat.max_eq_left hle_B1, hok_B1, hm_B1, hok_boot, B₁, bootOutBd, P]
  have hxM₂ : bfvEffMsg 2 Q 1 (bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1
      (.leveled (.arith .mul)) [xB₃, some (1, m₂)]) =
      some (max (mulNoise 2 2 Q 4 256 1 1 bootOutBd 1) 1, mOut) := by
    simp [hxB₃, bfvBootstrapEvalPlain, bfvLeveledEvalPlain, plainInterpretation,
      Cslib.Circuits.arithInterpretation, bfvEffMsg, bfvEffectiveBudget, bfvStepBudget,
      bfvRawBudget, noiseInterpretation, Nat.max_eq_left hle_b0, h1_ok, hok_boot,
      Nat.max_eq_left hle_B2, hok_B2, mOut, bootOutBd, P]
  have hdec := bfvLeveled_dec_eq_some P witBootAuts 1 (PMF.pure s) (PMF.pure e₁)
    (PMF.pure (er 0)) (fun _ => PMF.pure (er 0)) hpM₂ hxM₂
  exact ⟨hlt, hxM₁, hxB₃, by decide, hdec, fun A =>
    indCPADAdvantage_bfvBootstrap_eq_indCPAAdvantage P 2 1 3 witBootAuts 1 1 _ _ _ _ _
      (fun _ _ => ⟨by simpa [PMF.support_pure, P] using hs, by simpa [PMF.support_pure] using he₁,
        by simpa [PMF.support_pure, P] using her 0,
        fun _ => by simpa [PMF.support_pure, P] using her 0⟩)
      (fun _ _ _ _ => Nat.prime_two) (fun _ _ _ _ => hdvd)
      (fun _ _ _ => by simpa [PMF.support_pure] using he₁) A⟩

-- Witness 1 (Closed non-vacuous bootstrapped BFV with strict noise reduction, using deterministic
-- `PMF.pure` secret and error laws): `d = 2, p = 2, e = 1, r = 3, Q = 2 ^ 1024`, `b = 4`,
-- `ksLen = 256`, unit bounds. Exercises `.bootstrap` on fresh encryptions, `.leveled (.arith`
-- `.mul)` growing noise strictly above `bootOutBd`, a second `.bootstrap` strictly shrinking the
-- tracked budget back to `bootOutBd < B₁`, a second multiplication + exact decryption recovering
-- `mOut ≠ 0`, and `indCPADAdvantage = indCPAAdvantage`.
private example :
    ∃ (Q : ℕ) (_ : NeZero Q) (hdec_Q : Q ≤ 2 ^ (256 * 4)), Q = 2 ^ 1024 ∧
      let P : LeveledParams Q := ⟨4, 256, 1, 1, hdec_Q⟩
      let bootOutBd := bfvBootstrapOutBudget 2 Q 2 1 3 1 1 P
      let B₁ := mulNoise 2 2 Q 4 256 1 1 bootOutBd bootOutBd
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
      let e₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
      let e₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, -1]
      let er : Fin 256 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![-1, 1]
      let ar : Fin 256 → Negacyclic (ZMod Q) 2 :=
        fun j => castPoly (Negacyclic.ofCoeffs ![(j.val + 5 : ℤ), 7])
      let aa : Fin 256 → Negacyclic (ZMod Q) 2 :=
        fun j => castPoly (Negacyclic.ofCoeffs ![(11 : ℤ), j.val + 3])
      let rlk := kskEncrypt 4 (castPoly s) (castPoly s ^ 2) ar er
      let autk : Fin 1 → KeySwitchKey 2 Q 256 :=
        fun _ => kskEncrypt 4 (castPoly s) (galoisAutomorph 3 (by decide) (castPoly s)) aa er
      let bk : Fin 2 → Ciphertext 2 Q :=
        fun j => encrypt 16 (castPoly s) (castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])) e₁
          ((s.coeffs j : ZMod 16) • 1)
      let pk : BootstrapEvalKeys 2 Q 256 1 := ⟨⟨rlk, autk⟩, bk⟩
      let m₁ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
      let m₂ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![0, 1]
      let c₁ := encrypt 2 (castPoly (q := Q) s) (castPoly (Negacyclic.ofCoeffs ![(67 : ℤ), 89]))
        e₁ m₁
      let c₂ := encrypt 2 (castPoly (q := Q) s) (castPoly (Negacyclic.ofCoeffs ![(101 : ℤ), 131]))
        e₂ m₂
      let S := bfvBootstrapScheme P 2 1 3 witBootAuts 1 1
        (PMF.pure s) (PMF.pure e₁) (PMF.pure (er 0)) (PMF.pure e₁) (fun _ => PMF.pure (er 0))
      let xB₁ := bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1 .bootstrap [some (1, m₁)]
      let xB₂ := bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1 .bootstrap [some (1, m₂)]
      let xM₁ := bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1 (.leveled (.arith .mul)) [xB₁, xB₂]
      let xB₃ := bfvBootstrapEvalPlain P 2 1 3 witBootAuts 1 1 .bootstrap [xM₁]
      let cB₁ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk .bootstrap [some (1, c₁)]
      let cB₂ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk .bootstrap [some (1, c₂)]
      let cM₁ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk (.leveled (.arith .mul)) [cB₁, cB₂]
      let cB₃ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk .bootstrap [cM₁]
      let cM₂ := bfvBootstrapEvalCt P 2 1 3 witBootAuts 1 1 pk (.leveled (.arith .mul))
        [cB₃, some (1, c₂)]
      let mOut := m₁ * m₂ * m₂
      bootOutBd < B₁ ∧ xM₁ = some (B₁, m₁ * m₂) ∧ xB₃ = some (bootOutBd, m₁ * m₂) ∧
        mOut ≠ 0 ∧ S.dec s cM₂ = PMF.pure (some mOut) ∧
        ∀ A, indCPADAdvantage S A =
          indCPAAdvantage S
            (toPassiveAdversary S.evalPlain (bfvBootstrapIdealDecComp 2 1 1) A) :=
  ⟨witQ0, ⟨by simpa only [witQ0] using pow_ne_zero 1024 (by decide : (2 : ℕ) ≠ 0)⟩,
    by rw [witQ0, show 256 * 4 = 1024 from rfl], rfl,
    @witBoot_of_bounds witQ0
      ⟨by simpa only [witQ0] using pow_ne_zero 1024 (by decide : (2 : ℕ) ≠ 0)⟩
      (by rw [witQ0, show 256 * 4 = 1024 from rfl])
      ⟨2 ^ 1020, by rw [witQ0, show 2 ^ (1 + 3) = 2 ^ 4 from rfl, ← pow_add]⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

-- Witness 2 (Exact `Adv = 1` unguarded bootstrapped BFV attack in `1` decryption query):
-- `d = 2, p = 2, e = 1, r = 3, Q = 19` (`Q % 2 = 1`), `b = 5, ksLen = 1`, uniform `±1`
-- secret/key-error/bootstrapping-key-error laws, `errLaw = PMF.pure ![-2, 1]`.
private example :
    let P : LeveledParams 19 := ⟨5, 1, 1, 1, by decide⟩
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => if ω i then (1 : ℤ) else -1
    let e₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-2, 1]
    let eLaw := PMF.pure e₀
    let U := bfvBootstrapUnguardedScheme P 2 1 3 witBootAuts sLaw eLaw sLaw sLaw (fun _ => sLaw)
    (∀ s a m, decrypt 2 (castPoly (q := 19) s) (encrypt 2 (castPoly s) a e₀ m) = m) ∧
      bfvBudgetOk 2 19 5 = false ∧
      DecQueryBounded (liftLeveledAdv
        (bfvAddWrapAttackAdv (d := 2) (q := 19) (ksLen := 1) (m := 1) (by decide))) 1 ∧
      indCPADAdvantage U (liftLeveledAdv (bfvAddWrapAttackAdv (by decide))) = 1 := by
  intro P sLaw e₀ eLaw U
  refine ⟨fun s a m => decrypt_encrypt (B_v := 2) (castPoly s) a e₀ m
      (fun i => by fin_cases i <;> decide) (by decide),
    by decide, decQueryBounded_liftLeveledAdv (decQueryBounded_bfvAddWrapAttackAdv (by decide)),
    indCPADAdvantage_bfvBootstrapUnguarded_eq_one (by decide) P 3 witBootAuts sLaw eLaw sLaw sLaw
      (fun _ => sLaw) fun err herr => by
        simp only [eLaw, PMF.support_pure, Set.mem_singleton_iff] at herr
        subst herr
        exact ⟨ZMod.val_injective 2 (by
            rw [← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)]
            decide),
          ZMod.val_injective 2 (by
            rw [← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)]
            decide)⟩⟩

-- Witness 3 (Boundary cases): out-of-margin `.bootstrap` rejected with `none` (at `p = 2, r = 1`),
-- `bfvBudgetOk = false` collapse (composite `p = 4`), dead-margin `r = 0, p = 4` with both
-- `bfvBudgetOk` checks true and arbitrary unbounded `bkErrLaw`, and `d = 0, p = 4, r = 2` where
-- both guards hold yet `¬ Nat.Prime 4` and `¬ 4 ^ 3 ∣ 1001`.
private example :
    let P1 : LeveledParams 16 := ⟨4, 1, 1, 1, by decide⟩
    let P2 : LeveledParams 5 := ⟨3, 1, 1, 1, by decide⟩
    let P3 : LeveledParams 101 := ⟨7, 1, 1, 1, by decide⟩
    let P4 : LeveledParams 1001 := ⟨10, 1, 1, 1, by decide⟩
    let auts1 : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 1} := fun _ => ⟨1, by decide, by decide⟩
    let auts0 : Fin 0 → {k : ℕ // Odd k ∧ k.Coprime 0} := Fin.elim0
    bfvBootstrapMarginOk 2 16 2 1 1 1 0 = false ∧
      bfvBootstrapEvalPlain P1 2 1 1 witBootAuts 0 0 .bootstrap [some (0, 0)] = none ∧
      bfvBudgetOk 4 5 2 = false ∧
      (∀ (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ 1))
        (autErrLaw : Fin 1 → PMF (Negacyclic ℤ 1)) A,
        let S := bfvBootstrapScheme P2 4 1 2 auts1 2 1
          secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw
        indCPADAdvantage S A =
          indCPAAdvantage S (toPassiveAdversary S.evalPlain (bfvBootstrapIdealDecComp 4 1 2) A)) ∧
      (bfvBudgetOk 4 101 1 = true ∧
        bfvBudgetOk 4 101 (bfvBootstrapOutBudget 2 101 4 1 0 1 1 P3) = true ∧
        bfvBootstrapMarginOk 2 101 4 1 0 1 1 = false ∧
        ∀ (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ 2))
          (autErrLaw : Fin 1 → PMF (Negacyclic ℤ 2)) A,
          LeveledLawBounds P3 1 secretLaw errLaw rlkErrLaw autErrLaw →
          let S := bfvBootstrapScheme P3 4 1 0 witBootAuts 1 1
            secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw
          indCPADAdvantage S A =
            indCPAAdvantage S
              (toPassiveAdversary S.evalPlain (bfvBootstrapIdealDecComp 4 1 1) A)) ∧
      (bfvBudgetOk 4 1001 1 = true ∧
        bfvBudgetOk 4 1001 (bfvBootstrapOutBudget 0 1001 4 1 2 1 1 P4) = true ∧
        bfvBootstrapMarginOk 0 1001 4 1 2 1 1 = true ∧ ¬ Nat.Prime 4 ∧ ¬ 4 ^ 3 ∣ 1001 ∧
        ∀ (secretLaw errLaw rlkErrLaw bkErrLaw : PMF (Negacyclic ℤ 0))
          (autErrLaw : Fin 0 → PMF (Negacyclic ℤ 0)) A,
          let S := bfvBootstrapScheme P4 4 1 2 auts0 1 1
            secretLaw errLaw rlkErrLaw bkErrLaw autErrLaw
          indCPADAdvantage S A =
            indCPAAdvantage S
              (toPassiveAdversary S.evalPlain (bfvBootstrapIdealDecComp 4 1 1) A)) :=
  ⟨by decide, by decide, by decide,
    fun _ _ _ _ _ A =>
      indCPADAdvantage_bfvBootstrap_eq_indCPAAdvantage _ 4 1 2 _ 2 1 _ _ _ _ _
        (fun _ h => absurd h (by decide))
        (fun _ _ _ h => absurd (bfvBudgetOk_of_le (le_max_left 2 _) h) (by decide))
        (fun _ _ _ h => absurd (bfvBudgetOk_of_le (le_max_left 2 _) h) (by decide))
        (fun _ _ h => absurd (bfvBudgetOk_of_le (le_max_left 2 _) h) (by decide)) A,
    ⟨by decide, by decide +kernel, by decide, fun _ _ _ _ _ A hbd =>
      indCPADAdvantage_bfvBootstrap_eq_indCPAAdvantage _ 4 1 0 _ 1 1 _ _ _ _ _
        (fun _ _ => hbd)
        (fun _ _ hm _ => absurd hm (by decide))
        (fun _ _ hm _ => absurd hm (by decide))
        (fun _ hm _ => absurd hm (by decide)) A⟩,
    ⟨by decide, by decide +kernel, by decide, by decide, by decide, fun _ _ _ _ _ A =>
      indCPADAdvantage_bfvBootstrap_eq_indCPAAdvantage _ 4 1 2 _ 1 1 _ _ _ _ _
        (fun _ _ => ⟨fun _ _ i => i.elim0, fun _ _ i => i.elim0,
          fun _ _ i => i.elim0, fun j => j.elim0⟩)
        (fun _ hd _ _ => absurd rfl hd) (fun _ hd _ _ => absurd rfl hd)
        (fun _ _ _ _ _ i => i.elim0) A⟩⟩

end Cslib.Crypto.RLWE.BFV
