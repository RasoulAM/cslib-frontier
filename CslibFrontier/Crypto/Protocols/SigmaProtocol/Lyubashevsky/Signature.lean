/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort.RandomOracle
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky
import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Abort.View
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# Witness invariance, random-oracle signing, cache programming, and visible simulation

This module combines full-view witness invariance with the random-oracle formulation and simulation
hops for Lyubashevsky's bounded box signer:

1. **Full-view witness invariance (`lyubashevsky_transcript_eq`, `lyubashevsky_attempt_view_eq`,
   `lyubashevsky_sign_attempts_view_eq`, `lyubashevskySignBounded_witness_eq`).** Two bounded
   secrets with the same public key give the same full commitment/optional-response law, including
   aborted commitments, for fixed challenges, commitment-dependent challenges, independent attempt
   histories, and bounded signing.
2. **Canonical ROM signature scheme and adaptive witness invariance (`lyubashevskyROMSignature`).**
   `lyubashevskyROMSignature` is an all-attempt ROM variant of the bounded box signer whose
   signature is optional: signing runs all `K` attempts against the same memoizing cache even after
   an earlier attempt succeeds, agreeing with the stopping signer `fsAbortSignBounded` only in
   output law for a fixed hash (`fiatShamirAbort_sign_fixedHash`). For valid bounded witnesses of
   the same public key, the signing/cache law and every common adaptive forger's full
   output/cache/log law agree (`lyubashevskyROMSignature_sign_run_eq`,
   `lyubashevskyROMSignature_forger_run_eq`, `lyubashevskyROMSignature_worldRealize_eq`).
3. **Read-to-program hop (`closeTo_lyubashevskySign_program`).** Replacing all `K` memoized
   challenge reads by fresh programming retains aborted entries and the effects of later attempts
   after the first success, changing the joint signature and complete cache law by at most the sum
   of unconditional average-key commitment collision bounds.
4. **Visible signing simulation (`closeTo_lyubashevskySign_simulate`, `K ≤ 1`).** The one-attempt
   programmed signing hybrid `lyubashevskySignVisibleProg` draws a fresh challenge and prepends
   `(message, commitment) ↦ challenge` to the random oracle cache even on an abort and even if that
   key was already present, while `lyubashevskySignVisibleSim` caches only accepted transcripts.
   For `K`-attempt signing, `lyubashevskySimAttempts`, `lyubashevskySignAttemptsVisibleProg`, and
   `lyubashevskySignAttemptsVisibleSim` formulate the stopping secret-free simulator and the visible
   programmed and simulated experiments; this module proves the `K ≤ 1` reductions back to the
   single-attempt bridge, while the `K ≥ 2` induction (#2798) and the adaptive `Sign → Prog`
   composition remain separate obligations.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyROMSignature`: all-attempt ROM variant of the
  bounded box signer using the original key generator and masks.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySimCache`: updated cache after a simulated
  signing attempt, adding an entry on acceptance and leaving the cache unchanged on abort.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignVisibleProg`: one-attempt programmed signing
  hybrid with attempted-query cache programming and a visible oracle continuation.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignVisibleSim`: simulated signing experiment
  with accepted-transcript caching and a visible oracle continuation.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignFullProg`: full execution of the programmed
  signing hybrid retaining the final cache.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignFullSim`: full execution of the simulated
  signing experiment retaining the final cache.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySimAttempts`: stopping `K`-attempt secret-free
  simulator caching only the first accepted transcript.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsVisibleProg`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsVisibleSim`: `K`-attempt programmed
  hybrid and simulated signing experiments with a visible oracle continuation.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_transcript_eq`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_attempt_view_eq`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevsky_sign_attempts_view_eq`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBounded_eq_attempts_view`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignBounded_witness_eq`: full-view witness
  invariance.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyROMSignature_sign_run_eq`: same-key signing and
  final-cache equality.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyROMSignature_forger_run_eq`: adaptive full-view
  witness invariance.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskyROMSignature_worldRealize_eq`: canonical world
  and final verification invariance.
* `Cslib.Crypto.Protocols.SigmaProtocol.closeTo_lyubashevskySign_program`: the actual all-attempt
  signature and complete cache laws differ under read-to-program by at most the sum of
  unconditional average-key commitment collision bounds.
* `Cslib.Crypto.Protocols.SigmaProtocol.closeTo_lyubashevskySign_simulate`: one-attempt simulation
  bridge bounding the statistical distance between the programmed signing hybrid and simulated
  signing with accepted-transcript caching under any query-bounded visible continuation.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignVisibleProg_eq_sim_of_pure`: exact visible
  output agreement when the continuation makes zero oracle queries.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignVisibleProg_eq_bind_full`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignVisibleSim_eq_bind_full`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignVisibleProg_eq_map_full`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignVisibleSim_eq_map_full`: visible experiments
  factor through full executions and project their non-cache outputs when the continuation is pure.
* `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsVisibleProg_zero_eq_sim`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsVisibleProg_one_eq`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsVisibleSim_one_eq`: `K = 0` exact
  equality and `K = 1` agreement with the single-attempt visible experiments.
* `Cslib.Crypto.Protocols.SigmaProtocol.closeTo_lyubashevskySignAttempts_simulate_one`,
  `Cslib.Crypto.Protocols.SigmaProtocol.closeTo_lyubashevskySignAttempts_simulate_le_one`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsVisibleProg_eq_sim_of_pure_one`,
  `Cslib.Crypto.Protocols.SigmaProtocol.lyubashevskySignAttemptsVisibleProg_eq_sim_of_pure_le_one`:
  `K ≤ 1` simulation bounds and pure-continuation equalities reduced to the single-attempt bridge.

## References

* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009], Section 3.1.
* [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][Lyubashevsky2012]
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

/-! ### Full-view witness invariance for box lattice signatures -/

section View

open Probability Probability.PMF
open scoped _root_.Matrix

variable {n m k q η γ β : ℕ}
  {S S' : Matrix (Fin m) (Fin k) ℤ}
  {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}

/-- Bounded witnesses of the same public key have identical full fixed-challenge transcript
laws. In particular, the commitment remains visible when the prover aborts. -/
theorem lyubashevsky_transcript_eq (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hS : lyubashevskyRelation η S y) (hS' : lyubashevskyRelation η S' y) (c : BitString k) :
    (lyubashevsky n m k q γ β).transcript S y c =
      (lyubashevsky n m k q γ β).transcript S' y c := by
  apply transcript_eq_of_acceptedTranscript_eq
  · rfl
  · exact ((lyubashevsky_nonAbortSpecialHVZK hβ hη).acceptedTranscript_eq S y hS c).symm.trans
      ((lyubashevsky_nonAbortSpecialHVZK hβ hη).acceptedTranscript_eq S' y hS' c)

/-- The full attempt law is witness-invariant even when the challenge is selected from the
commitment, provided both experiments use the same challenge function and public key. -/
theorem lyubashevsky_attempt_view_eq (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hS : lyubashevskyRelation η S y) (hS' : lyubashevskyRelation η S' y)
    (challenge : (Fin n → ZMod q) → BitString k) :
    (((lyubashevsky n m k q γ β).commit S y).map fun ts =>
      (ts.1, (lyubashevsky n m k q γ β).respond S y ts.2 (challenge ts.1))) =
    ((lyubashevsky n m k q γ β).commit S' y).map fun ts =>
      (ts.1, (lyubashevsky n m k q γ β).respond S' y ts.2 (challenge ts.1)) :=
  map_respond_challenge_eq_of_transcript_eq _
    (lyubashevsky_transcript_eq hβ hη hS hS') challenge

/-- The full history of `K` independent exact attempts is witness-invariant. Every attempt
retains its hash input, challenge and optional response, including aborted commitments. This
history evaluates all `K` attempts; it is not a stopped or adaptive random-oracle trace. -/
theorem lyubashevsky_sign_attempts_view_eq {M : Type} (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hS : lyubashevskyRelation η S y) (hS' : lyubashevskyRelation η S' y)
    (hash : M × (Fin n → ZMod q) → BitString k) (msg : M) (K : ℕ) :
    iid (((lyubashevsky n m k q γ β).commit S y).map fun ts =>
      ((msg, ts.1), hash (msg, ts.1),
        (lyubashevsky n m k q γ β).respond S y ts.2 (hash (msg, ts.1)))) K =
    iid (((lyubashevsky n m k q γ β).commit S' y).map fun ts =>
      ((msg, ts.1), hash (msg, ts.1),
        (lyubashevsky n m k q γ β).respond S' y ts.2 (hash (msg, ts.1)))) K := by
  have h := congrArg (PMF.map fun pair => ((msg, pair.1), hash (msg, pair.1), pair.2))
    (lyubashevsky_attempt_view_eq hβ hη hS hS' (fun w => hash (msg, w)))
  simp only [PMF.map_comp, Function.comp_def] at h
  exact congrArg (fun law => iid law K) h

/-- Selecting the first successful response from the full independent attempt history gives
exactly the existing bounded signer. Its output hides aborted commitments; the history does not. -/
theorem lyubashevskySignBounded_eq_attempts_view {M : Type}
    (hash : M × (Fin n → ZMod q) → BitString k) (msg : M) (K : ℕ) :
    fsAbortSignBounded (lyubashevsky n m k q γ β) hash K S y msg =
    (iid (((lyubashevsky n m k q γ β).commit S y).map fun ts =>
      ((msg, ts.1), hash (msg, ts.1),
        (lyubashevsky n m k q γ β).respond S y ts.2 (hash (msg, ts.1)))) K).map fun views =>
      (((List.ofFn views).map fun ((_, w), _, response) => response.map fun z => (w, z)).find?
        Option.isSome).getD none := by
  simpa only [Option.map_id, PMF.map_id, fsAbortSignAttempt, fsAbortSignStep, iid_map,
    PMF.map_comp, Function.comp_def, List.map_ofFn, List.map_map, id_eq] using
      fsAbortSignBounded_map_eq_iid (lyubashevsky n m k q γ β) hash id K S y msg

/-- The existing bounded signer has the same exact law for two bounded secrets of one public
key, for any common deterministic hash. This follows from the complete attempt-history law. -/
theorem lyubashevskySignBounded_witness_eq {M : Type} (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hS : lyubashevskyRelation η S y) (hS' : lyubashevskyRelation η S' y)
    (hash : M × (Fin n → ZMod q) → BitString k) (msg : M) (K : ℕ) :
    fsAbortSignBounded (lyubashevsky n m k q γ β) hash K S y msg =
      fsAbortSignBounded (lyubashevsky n m k q γ β) hash K S' y msg := by
  rw [lyubashevskySignBounded_eq_attempts_view, lyubashevskySignBounded_eq_attempts_view,
    lyubashevsky_sign_attempts_view_eq hβ hη hS hS']

end View

end Cslib.Crypto.Protocols.SigmaProtocol

end

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

/-! ### Bounded lattice signatures in the canonical random-oracle game -/

section RandomOracle

open Probability OracleComp ROMSignature
open scoped _root_.Matrix

/-- All-attempt ROM variant of the bounded box signer as a canonical `ROMSignature.Scheme`.
Unlike `fsAbortSignBounded` and the repeat-until-success signer of [Lyubashevsky2009], which stop
at the first success, signing executes all `K` attempts against the shared cache and agrees with
`fsAbortSignBounded` only in output law for a fixed hash (`fiatShamirAbort_sign_fixedHash`). The
secret key contains its public key as in `fiatShamir`; `none` is an abort, and verification
rejects it. -/
noncomputable def lyubashevskyROMSignature (M : Type) (n m k q η γ β K : ℕ) [NeZero q] :
    Scheme
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q))
      (Matrix (Fin m) (Fin k) ℤ ×
        (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)))
      M (Option ((Fin n → ZMod q) × (Fin m → ℤ)))
      (M × (Fin n → ZMod q)) (BitString k) :=
  fiatShamirAbort (lyubashevsky n m k q γ β) (lyubashevskyKeyGen n m k q η) K

variable {M : Type} [DecidableEq M] {n m k q η γ β K : ℕ} [NeZero q]
  {S S' : Matrix (Fin m) (Fin k) ℤ}
  {y : Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)}

/-- The joint signature and final cache law is independent of the bounded witness for a
fixed public key. All attempted hash points, including aborts, contribute to that cache. -/
theorem lyubashevskyROMSignature_sign_run_eq (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hS : lyubashevskyRelation η S y) (hS' : lyubashevskyRelation η S' y)
    (msg : M) (cache : List ((M × (Fin n → ZMod q)) × BitString k)) :
    let scheme := lyubashevskyROMSignature M n m k q η γ β K
    ((scheme.signCoins (S, y) msg).bind fun coins =>
      (interpret (oracle (BitString k)) (scheme.sign (S, y) msg coins)).run cache) =
    (scheme.signCoins (S', y) msg).bind fun coins =>
      (interpret (oracle (BitString k)) (scheme.sign (S', y) msg coins)).run cache :=
  fiatShamirAbortSign_run_eq_of_transcript_eq _ _
    (lyubashevsky_transcript_eq hβ hη hS hS') msg K cache

/-- Any common adaptive forger has identical output, final hash cache and queried-message log
for valid bounded witnesses of one public key. The program may depend on that public key. -/
theorem lyubashevskyROMSignature_forger_run_eq (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hS : lyubashevskyRelation η S y) (hS' : lyubashevskyRelation η S' y)
    {α : Type}
    (program : OracleComp (ForgerSpec M (M × (Fin n → ZMod q))
      (Option ((Fin n → ZMod q) × (Fin m → ℤ))) (BitString k)) α)
    (state : List ((M × (Fin n → ZMod q)) × BitString k) × List M) :
    (interpret (handler (lyubashevskyROMSignature M n m k q η γ β K) (S, y)) program).run state =
    (interpret (handler (lyubashevskyROMSignature M n m k q η γ β K) (S', y)) program).run state :=
  fiatShamirAbort_forger_run_eq_of_transcript_eq _ _ K
    (lyubashevsky_transcript_eq hβ hη hS hS') program state

/-- The canonical randomized forger also has the same full view after averaging its explicit
coins. Its program receives the common public key, not the chosen witness. -/
theorem lyubashevskyROMSignature_forger_eq (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hS : lyubashevskyRelation η S y) (hS' : lyubashevskyRelation η S' y)
    (A : Forger
      (Matrix (Fin n) (Fin m) (ZMod q) × Matrix (Fin n) (Fin k) (ZMod q)) M
      (Option ((Fin n → ZMod q) × (Fin m → ℤ))) (M × (Fin n → ZMod q)) (BitString k))
    (state : List ((M × (Fin n → ZMod q)) × BitString k) × List M) :
    (do
      let coins ← A.coins
      (interpret (handler (lyubashevskyROMSignature M n m k q η γ β K) (S, y))
        (A.forge y coins)).run state) = (do
      let coins ← A.coins
      (interpret (handler (lyubashevskyROMSignature M n m k q η γ β K) (S', y))
        (A.forge y coins)).run state) := by
  congr 1 with coins : 1
  exact lyubashevskyROMSignature_forger_run_eq hβ hη hS hS' (A.forge y coins) state

/-- A probabilistic forger and final verification in the canonical world have the same law
for either bounded witness. Verification uses the common public key and the forger's final
cache. The acceptance rule may inspect the complete signing log, including aborted replies. -/
theorem lyubashevskyROMSignature_worldRealize_eq (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hS : lyubashevskyRelation η S y) (hS' : lyubashevskyRelation η S' y)
    (forger : ProbOracleComp (ForgerSpec M (M × (Fin n → ZMod q))
      (Option ((Fin n → ZMod q) × (Fin m → ℤ))) (BitString k))
      (M × Option ((Fin n → ZMod q) × (Fin m → ℤ))))
    (accept : Bool → (M × Option ((Fin n → ZMod q) × (Fin m → ℤ))) →
      List (M × Option ((Fin n → ZMod q) × (Fin m → ℤ))) → Bool) :
    let scheme := lyubashevskyROMSignature M n m k q η γ β K
    Interactive.World.eval (world scheme (S, y)) (worldRealize scheme y forger accept) =
      Interactive.World.eval (world scheme (S', y)) (worldRealize scheme y forger accept) := by
  dsimp only [lyubashevskyROMSignature]
  rw [fiatShamirAbort_world_eq_of_transcript_eq _ _ K
    (lyubashevsky_transcript_eq hβ hη hS hS')]

end RandomOracle

end Cslib.Crypto.Protocols.SigmaProtocol

end

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

/-! ### Programming every bounded signing attempt -/

section Programming

open Probability Probability.PMF OracleComp ROMSignature Interactive
open scoped _root_.Matrix ENNReal

private theorem closeTo_attempt_program {Ω M : Type} [DecidableEq M]
    (n m k q γ β Q : ℕ) [Fact q.Prime] (hγ : 2 * γ < q)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (hcache : ∀ A h, h ∈ (H A).support → (cache h).length ≤ Q) :
    CloseTo
      (do
        let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
        let h ← H A
        let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
        let out ← (interpret (oracle (BitString k))
          ((fun c => (coin.1, (lyubashevsky n m k q γ β).respond (S h) (A, T A h) coin.2 c)) <$>
            OracleComp.query (msg h, coin.1))).run (cache h)
        return (A, h, out))
      (do
        let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
        let h ← H A
        let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
        let c ← PMF.uniformOfFintype (BitString k)
        return (A, h, ((coin.1,
          (lyubashevsky n m k q γ β).respond (S h) (A, T A h) coin.2 c),
          ((msg h, coin.1), c) :: cache h)))
      (Q / (q : ℝ≥0∞) ^ n +
        ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2)) := by
  classical
  let src : PMF (Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      ((Fin n → ZMod q) × (Fin m → ℤ))) := do
    let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
    let h ← H A
    let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
    return (A, h, coin)
  let hit := fun a : Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      ((Fin n → ZMod q) × (Fin m → ℤ)) =>
    ((cache a.2.1).lookup (msg a.2.1, a.2.2.1)).isSome
  let real := fun a : Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      ((Fin n → ZMod q) × (Fin m → ℤ)) =>
    ((interpret (oracle (BitString k))
      ((fun c => (a.2.2.1,
          (lyubashevsky n m k q γ β).respond (S a.2.1) (a.1, T a.1 a.2.1) a.2.2.2 c)) <$>
        OracleComp.query (msg a.2.1, a.2.2.1))).run (cache a.2.1)).map
        (fun out => (a.1, a.2.1, out))
  let programmed := fun a : Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      ((Fin n → ZMod q) × (Fin m → ℤ)) =>
    (PMF.uniformOfFintype (BitString k)).map fun c =>
      (a.1, a.2.1, ((a.2.2.1,
        (lyubashevsky n m k q γ β).respond (S a.2.1) (a.1, T a.1 a.2.1) a.2.2.2 c),
        ((msg a.2.1, a.2.2.1), c) :: cache a.2.1))
  have hc := CloseTo.bind_of_eq_on src real programmed {a | hit a} fun a _ hgood => by
    have hlookup : (cache a.2.1).lookup (msg a.2.1, a.2.2.1) = none := by
      cases hq : (cache a.2.1).lookup (msg a.2.1, a.2.2.1)
      · rfl
      · exact (hgood (by simp only [Set.mem_ofPred_eq, hit, hq, Option.isSome_some])).elim
    dsimp only [real, programmed]
    simp only [interp_norm, pmf_norm]
    change ((oracle (BitString k) (msg a.2.1, a.2.2.1) (cache a.2.1)).map _) = _
    rw [oracle, memoize_of_none _ _ _ hlookup]
    simp only [pmf_norm]
    rfl
  have hb := lyubashevsky_commit_lookup_le n m k q γ β Q hγ H S T msg cache hcache
  have hbound : src.toOuterMeasure {a | hit a} ≤
      Q / (q : ℝ≥0∞) ^ n +
        ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2) := by
    rw [← Cslib.Probability.PMF.map_apply_eq_toOuterMeasure src hit true]
    simpa only [pmf_norm, src, hit] using hb
  simpa only [pmf_norm, src, real, programmed, PMF.map] using hc.mono hbound

/-- Replacing all `K` memoized challenge reads by fresh programming changes the joint signature
and full cache law by the finite sum of prior-cache collision bounds. Every attempt executes,
including after the first success, and every programmed entry is retained even on abort. -/
theorem closeTo_lyubashevskySign_program {Ω M : Type} [DecidableEq M]
    (n m k q γ β K Q : ℕ) [Fact q.Prime] (hγ : 2 * γ < q)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (hcache : ∀ A h, h ∈ (H A).support → (cache h).length ≤ Q) :
    CloseTo
      (do
        let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
        let h ← H A
        let out ← (iid ((lyubashevsky n m k q γ β).commit (S h) (A, T A h)) K).bind fun coins =>
          (interpret (oracle (BitString k))
            (fiatShamirAbortSign (lyubashevsky n m k q γ β)
              (S h, (A, T A h)) (msg h) K coins)).run (cache h)
        return (A, h, out))
      (do
        let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
        let h ← H A
        let out ← (iid ((lyubashevsky n m k q γ β).commit (S h) (A, T A h)) K).bind fun coins =>
          (interpret (m := StateT (List ((M × (Fin n → ZMod q)) × BitString k)) PMF)
            (fun point curCache => (PMF.uniformOfFintype (BitString k)).map
            (fun c => (c, (point, c) :: curCache)))
            (fiatShamirAbortSign (lyubashevsky n m k q γ β)
              (S h, (A, T A h)) (msg h) K coins)).run (cache h)
        return (A, h, out))
      (∑ j ∈ Finset.range K, ((Q + j : ℕ) / (q : ℝ≥0∞) ^ n +
        ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2))) := by
  classical
  induction K generalizing Ω Q with
  | zero =>
    simp only [pmf_norm, iid, fiatShamirAbortSign, run_interpret_pure, Finset.range_zero,
      Finset.sum_empty]
    exact CloseTo.refl _
  | succ K ih =>
    -- Retain the programmed first attempt as public history, without conditioning on its hit.
    let History := Ω × (((Fin n → ZMod q) × Option (Fin m → ℤ)) ×
      List ((M × (Fin n → ZMod q)) × BitString k))
    let history : Matrix (Fin n) (Fin m) (ZMod q) → PMF History := fun A => do
      let h ← H A
      let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
      let c ← PMF.uniformOfFintype (BitString k)
      return (h, ((coin.1, (lyubashevsky n m k q γ β).respond (S h) (A, T A h) coin.2 c),
        ((msg h, coin.1), c) :: cache h))
    have hlength (A) (v) (hv : v ∈ (history A).support) : v.2.2.length ≤ Q + 1 := by
      supp_cases hv [history] with ⟨h, hh, _, _, _, _, rfl⟩
      exact Nat.succ_le_succ (hcache A h hh)
    let combine := fun (A : Matrix (Fin n) (Fin m) (ZMod q)) (v : History)
        (later : Option ((Fin n → ZMod q) × (Fin m → ℤ)) ×
          List ((M × (Fin n → ZMod q)) × BitString k)) =>
      (A, v.1, ((v.2.1.2.map fun z => (v.2.1.1, z)).orElse (fun _ => later.1), later.2))
    have htail := (ih (Q + 1) history (fun v => S v.1) (fun A v => T A v.1)
      (fun v => msg v.1) (fun v => v.2.2) hlength).map
      (fun out => combine out.1 out.2.1 out.2.2)
    -- Use the same real continuation for the first hop, then the induction hypothesis.
    have hhead := (closeTo_attempt_program n m k q γ β Q hγ H S T msg cache hcache).bind_left
      (fun out => ((iid ((lyubashevsky n m k q γ β).commit (S out.2.1)
        (out.1, T out.1 out.2.1)) K).bind fun coins =>
        (interpret (oracle (BitString k))
          (fiatShamirAbortSign (lyubashevsky n m k q γ β)
            (S out.2.1, (out.1, T out.1 out.2.1)) (msg out.2.1) K coins)).run out.2.2.2).map
              (fun later => combine out.1 (out.2.1, out.2.2) later))
    simp only [pmf_norm, history, PMF.map] at htail hhead
    have hboth := hhead.trans htail
    simp only [pmf_norm, fiatShamirAbortSign_run_succ, PMF.map]
    simp only [interp_norm, pmf_norm, PMF.map, combine] at hboth ⊢
    simp only [StateT.run, PMF.bind_bind, PMF.pure_bind] at hboth ⊢
    simpa only [Finset.sum_range_succ', Nat.add_zero, add_assoc, add_left_comm, add_comm]
      using hboth

end Programming

/-! ### Visible signing simulation -/

section Simulation

open Probability Probability.PMF OracleComp ROMSignature Interactive RandomOracle
open scoped _root_.Matrix ENNReal

private theorem counterfactual_hit_le {Ω M α : Type} [DecidableEq M]
    (n m k q γ β R : ℕ) [Fact q.Prime] (hγ : 2 * γ < q)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (next : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α)
    (hnext : ∀ A h, h ∈ (H A).support → IsQueryBounded (next A h) R) :
    (do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
      let trace ← (interpret (withTranscript (oracle (BitString k))) (next A h)).run (cache h, [])
      return ((trace.2.2.map
          fun entry : (Σ _ : M × (Fin n → ZMod q), BitString k) => (entry.1, entry.2)).lookup
            (msg h, coin.1)).isSome) true ≤
    R / (q : ℝ≥0∞) ^ n +
      ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2) := by
  classical
  let entryToPair : (Σ _ : M × (Fin n → ZMod q), BitString k) →
      (M × (Fin n → ZMod q)) × BitString k :=
    fun entry => (entry.1, entry.2)
  let history := fun A => do
    let h ← H A
    let trace ← (interpret (withTranscript (oracle (BitString k))) (next A h)).run (cache h, [])
    return (h, trace)
  have hlength : ∀ A v, v ∈ (history A).support →
      (v.2.2.2.map entryToPair).length ≤ R := by
    intro A v hv
    supp_cases hv [history] with ⟨h, hh, trace, ht, rfl⟩
    simpa only [List.length_map] using
      (hnext A h hh).length_transcript_le (oracle (BitString k)) ht
  have hb := lyubashevsky_commit_lookup_le n m k q γ β R hγ history
    (fun v => S v.1) (fun A v => T A v.1) (fun v => msg v.1)
    (fun v => v.2.2.2.map entryToPair) hlength
  rhl_swap left trace before coin
  simpa only [pmf_norm, history] using hb

/-- Update the random oracle cache after a simulated signing attempt. On an accepted transcript
`(t, z)`, the commitment-challenge pair `((msg, t), c)` is prepended to the cache; on an abort,
the cache is left unchanged. -/
@[expose] def lyubashevskySimCache {M T Z C : Type} (msg : M) (c : C) (cache : List ((M × T) × C)) :
    Option (T × Z) → List ((M × T) × C)
  | some (t, _) => ((msg, t), c) :: cache
  | none => cache

@[simp] theorem lyubashevskySimCache_none {M T Z C : Type} (msg : M) (c : C)
    (cache : List ((M × T) × C)) :
    lyubashevskySimCache msg c cache (none : Option (T × Z)) = cache := rfl

@[simp] theorem lyubashevskySimCache_some {M T Z C : Type} (msg : M) (c : C)
    (cache : List ((M × T) × C)) (t : T) (z : Z) :
    lyubashevskySimCache msg c cache (some (t, z)) = ((msg, t), c) :: cache := rfl

theorem lyubashevskySimCache_eq_nil_iff {M T Z C : Type} (msg : M) (c : C)
    (cache : List ((M × T) × C)) (view : Option (T × Z)) :
    lyubashevskySimCache msg c cache view = [] ↔ cache = [] ∧ view = none := by
  cases view <;> simp [lyubashevskySimCache]

private theorem hybrid_eq_simulate {Ω M α : Type} [DecidableEq M]
    (n m k q η γ β : ℕ) [Fact q.Prime] (hβ : β ≤ γ) (hη : k * η ≤ β)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation η (S h) (A, T A h))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    (do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
      let c ← PMF.uniformOfFintype (BitString k)
      let sig := ((lyubashevsky n m k q γ β).respond (S h) (A, T A h) coin.2 c).map
        fun z => (coin.1, z)
      let out ← (interpret (oracle (BitString k)) (cont A h sig)).run
        (lyubashevskySimCache (msg h) c (cache h) sig)
      return (A, h, out.1)) =
    (do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let c ← PMF.uniformOfFintype (BitString k)
      let view ← lyubashevskySimulate n m k q γ β (A, T A h) c
      let out ← (interpret (oracle (BitString k)) (cont A h view)).run
        (lyubashevskySimCache (msg h) c (cache h) view)
      return (A, h, out.1)) := by
  peel_binds A h c
  rw [(lyubashevsky_nonAbortSpecialHVZK (n := n) (m := m) (k := k) (q := q)
    (γ := γ) (β := β) hβ hη).acceptedTranscript_eq (S h) (A, T A h) (hvalid A h h_mem) c]
  simp only [acceptedTranscript, transcript, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_map, Function.comp_def]

private theorem outerMeasure_entry_le_lookup_isSome {M α : Type} [DecidableEq M]
    {n k q : ℕ}
    (μ : PMF (α × List ((M × (Fin n → ZMod q)) × BitString k) ×
      List (Σ _ : M × (Fin n → ZMod q), BitString k)))
    (target : M × (Fin n → ZMod q)) :
    μ.toOuterMeasure
      {out : α × List ((M × (Fin n → ZMod q)) × BitString k) ×
        List (Σ _ : M × (Fin n → ZMod q), BitString k) | ∃ entry ∈ out.2.2, entry.1 = target} ≤
      (μ.map fun (trace : α × List ((M × (Fin n → ZMod q)) × BitString k) ×
        List (Σ _ : M × (Fin n → ZMod q), BitString k)) =>
        ((trace.2.2.map
          (fun entry : Σ _ : M × (Fin n → ZMod q), BitString k => (entry.1, entry.2))).lookup
            target).isSome) true := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact μ.toOuterMeasure.mono fun out hout => (entry_mem_iff_lookup_isSome out.2.2 target).mp hout

/-- The one-attempt programmed signing hybrid with attempted-query cache programming
and a visible oracle continuation. Note: this programs the cache by prepending `(msg, t) ↦ c`
even on an abort; the transport from honest memoizing signing (`Sign → Prog`) is a separate
obligation. -/
noncomputable def lyubashevskySignVisibleProg {Ω M α : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × Ω × α) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
  let h ← H A
  let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
  let c ← PMF.uniformOfFintype (BitString k)
  let sig := ((lyubashevsky n m k q γ β).respond (S h) (A, T A h) coin.2 c).map
    fun z => (coin.1, z)
  let out ← (interpret (oracle (BitString k)) (cont A h sig)).run
    (((msg h, coin.1), c) :: cache h)
  return (A, h, out.1)

/-- The simulated signing experiment with accepted-transcript caching
and a visible oracle continuation. -/
noncomputable def lyubashevskySignVisibleSim {Ω M α : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × Ω × α) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
  let h ← H A
  let c ← PMF.uniformOfFintype (BitString k)
  let view ← lyubashevskySimulate n m k q γ β (A, T A h) c
  let out ← (interpret (oracle (BitString k)) (cont A h view)).run
    (lyubashevskySimCache (msg h) c (cache h) view)
  return (A, h, out.1)

/-- Full execution of the programmed signing hybrid, returning public matrix `A`, secret context
`h`, optional signature `sig`, and final random oracle cache. -/
@[expose] noncomputable def lyubashevskySignFullProg {Ω M : Type}
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k)) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) ×
      List ((M × (Fin n → ZMod q)) × BitString k)) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
  let h ← H A
  let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
  let c ← PMF.uniformOfFintype (BitString k)
  let sig := ((lyubashevsky n m k q γ β).respond (S h) (A, T A h) coin.2 c).map
    fun z => (coin.1, z)
  return (A, h, sig, ((msg h, coin.1), c) :: cache h)

/-- Full execution of the simulated signing experiment, returning public matrix `A`, secret
context `h`, simulated transcript `view`, and updated random oracle cache. -/
@[expose] noncomputable def lyubashevskySignFullSim {Ω M : Type}
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k)) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) ×
      List ((M × (Fin n → ZMod q)) × BitString k)) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
  let h ← H A
  let c ← PMF.uniformOfFintype (BitString k)
  let view ← lyubashevskySimulate n m k q γ β (A, T A h) c
  return (A, h, view, lyubashevskySimCache (msg h) c (cache h) view)

theorem lyubashevskySignVisibleProg_eq_pure {Ω M α : Type} [DecidableEq M]
    (n m k q : ℕ) [NeZero q] (γ β : ℕ)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (f : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Option ((Fin n → ZMod q) × (Fin m → ℤ)) → α) :
    lyubashevskySignVisibleProg n m k q γ β H S T msg cache (fun A h sig => pure (f A h sig)) =
    do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
      let c ← PMF.uniformOfFintype (BitString k)
      let sig := ((lyubashevsky n m k q γ β).respond (S h) (A, T A h) coin.2 c).map
        fun z => (coin.1, z)
      return (A, h, f A h sig) := by
  simp only [interp_norm, pmf_norm, lyubashevskySignVisibleProg]

theorem lyubashevskySignVisibleSim_eq_pure {Ω M α : Type} [DecidableEq M]
    (n m k q : ℕ) [NeZero q] (γ β : ℕ)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (f : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Option ((Fin n → ZMod q) × (Fin m → ℤ)) → α) :
    lyubashevskySignVisibleSim n m k q γ β H T msg cache (fun A h sig => pure (f A h sig)) =
    do
      let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
      let h ← H A
      let c ← PMF.uniformOfFintype (BitString k)
      let view ← lyubashevskySimulate n m k q γ β (A, T A h) c
      return (A, h, f A h view) := by
  simp only [interp_norm, pmf_norm, lyubashevskySignVisibleSim]

/-- The visible programmed experiment runs `cont` from the final state of
`lyubashevskySignFullProg`. -/
theorem lyubashevskySignVisibleProg_eq_bind_full {Ω M α : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    lyubashevskySignVisibleProg n m k q γ β H S T msg cache cont =
      (lyubashevskySignFullProg n m k q γ β H S T msg cache).bind fun (A, h, sig, curCache) =>
        ((interpret (oracle (BitString k)) (cont A h sig)).run curCache).map
          fun out => (A, h, out.1) := by
  simp only [pmf_norm, lyubashevskySignVisibleProg, lyubashevskySignFullProg, PMF.map]

/-- The visible simulated experiment runs `cont` from the final state of
`lyubashevskySignFullSim`. -/
theorem lyubashevskySignVisibleSim_eq_bind_full {Ω M α : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    lyubashevskySignVisibleSim n m k q γ β H T msg cache cont =
      (lyubashevskySignFullSim n m k q γ β H T msg cache).bind fun (A, h, view, curCache) =>
        ((interpret (oracle (BitString k)) (cont A h view)).run curCache).map
          fun out => (A, h, out.1) := by
  simp only [pmf_norm, lyubashevskySignVisibleSim, lyubashevskySignFullSim, PMF.map]

@[simp] theorem lyubashevskySignVisibleProg_eq_map_full {Ω M : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k)) :
    lyubashevskySignVisibleProg n m k q γ β H S T msg cache (fun _ _ sig => pure sig) =
      (lyubashevskySignFullProg n m k q γ β H S T msg cache).map
        fun (A, h, sig, _) => (A, h, sig) := by
  simp only [pmf_norm, lyubashevskySignVisibleProg_eq_pure, lyubashevskySignFullProg, PMF.map]

@[simp] theorem lyubashevskySignVisibleSim_eq_map_full {Ω M : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k)) :
    lyubashevskySignVisibleSim n m k q γ β H T msg cache (fun _ _ view => pure view) =
      (lyubashevskySignFullSim n m k q γ β H T msg cache).map
        fun (A, h, view, _) => (A, h, view) := by
  simp only [pmf_norm, lyubashevskySignVisibleSim_eq_pure, lyubashevskySignFullSim, PMF.map]

/-- When the continuation makes zero oracle queries, the visible output of the programmed
signing hybrid and that of the simulated transcript are identically distributed. -/
public theorem lyubashevskySignVisibleProg_eq_sim_of_pure {Ω M α : Type} [DecidableEq M]
    (n m k q η γ β : ℕ) [Fact q.Prime] (hβ : β ≤ γ) (hη : k * η ≤ β)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation η (S h) (A, T A h))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (f : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) → α) :
    lyubashevskySignVisibleProg n m k q γ β H S T msg cache (fun A h sig => pure (f A h sig)) =
      lyubashevskySignVisibleSim n m k q γ β H T msg cache (fun A h sig => pure (f A h sig)) := by
  simpa only [lyubashevskySignVisibleProg_eq_pure, lyubashevskySignVisibleSim_eq_pure,
    interp_norm, pmf_norm] using
    hybrid_eq_simulate n m k q η γ β hβ hη H S T hvalid msg cache fun A h sig => pure (f A h sig)

/-- One-attempt signing simulation through a visible oracle continuation:
the visible output of the one-attempt programmed signing hybrid
and of the simulated transcript differ by at most the unconditioned commitment collision bound. -/
public theorem closeTo_lyubashevskySign_simulate {Ω M α : Type} [DecidableEq M]
    (n m k q η γ β R : ℕ) [Fact q.Prime] (hγ : 2 * γ < q) (hβ : β ≤ γ) (hη : k * η ≤ β)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation η (S h) (A, T A h))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α)
    (hcont : ∀ A h sig, h ∈ (H A).support → IsQueryBounded (cont A h sig) R) :
    CloseTo
      (lyubashevskySignVisibleProg n m k q γ β H S T msg cache cont)
      (lyubashevskySignVisibleSim n m k q γ β H T msg cache cont)
      (R / (q : ℝ≥0∞) ^ n +
        ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2)) := by
  classical
  have hsim := hybrid_eq_simulate (n := n) (m := m) (k := k) (q := q) (η := η) (γ := γ) (β := β)
    hβ hη H S T hvalid msg cache cont
  let src : PMF (Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      ((Fin n → ZMod q) × (Fin m → ℤ)) × BitString k) := do
    let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
    let h ← H A
    let coin ← (lyubashevsky n m k q γ β).commit (S h) (A, T A h)
    let c ← PMF.uniformOfFintype (BitString k)
    return (A, h, coin, c)
  let f (a : Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      ((Fin n → ZMod q) × (Fin m → ℤ)) × BitString k) :=
    let sig := ((lyubashevsky n m k q γ β).respond (S a.2.1) (a.1, T a.1 a.2.1)
      a.2.2.1.2 a.2.2.2).map fun z => (a.2.2.1.1, z)
    ((interpret (oracle (BitString k)) (cont a.1 a.2.1 sig)).run
      (((msg a.2.1, a.2.2.1.1), a.2.2.2) :: cache a.2.1)).map fun out => (a.1, a.2.1, out.1)
  let g (a : Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      ((Fin n → ZMod q) × (Fin m → ℤ)) × BitString k) :=
    let sig := ((lyubashevsky n m k q γ β).respond (S a.2.1) (a.1, T a.1 a.2.1)
      a.2.2.1.2 a.2.2.2).map fun z => (a.2.2.1.1, z)
    ((interpret (oracle (BitString k)) (cont a.1 a.2.1 sig)).run
      (lyubashevskySimCache (msg a.2.1) a.2.2.2 (cache a.2.1) sig)).map
        fun out => (a.1, a.2.1, out.1)
  let entryToPair (entry : Σ _ : M × (Fin n → ZMod q), BitString k) := (entry.1, entry.2)
  let err (a : Matrix (Fin n) (Fin m) (ZMod q) × Ω ×
      ((Fin n → ZMod q) × (Fin m → ℤ)) × BitString k) :=
    (((interpret (withTranscript (oracle (BitString k)))
      (cont a.1 a.2.1 none)).run (cache a.2.1, [])).map
        fun trace => ((trace.2.2.map entryToPair).lookup
          (msg a.2.1, a.2.2.1.1)).isSome)
  have hc : CloseTo (src.bind f) (src.bind g) ((src.bind err) true) := by
    rw [PMF.bind_apply]
    refine CloseTo.bind_right_tsum src fun a _ => ?_
    cases hsig : (lyubashevsky n m k q γ β).respond (S a.2.1) (a.1, T a.1 a.2.1)
      a.2.2.1.2 a.2.2.2 with
    | some z =>
      simp only [f, g, hsig, Option.map_some, lyubashevskySimCache_some]
      exact (CloseTo.refl _).mono zero_le
    | none =>
      simp only [f, g, hsig, Option.map_none, lyubashevskySimCache_none]
      have hpost := (closeTo_run_interpret_memoize_cons
        (fun _ : M × (Fin n → ZMod q) => PMF.uniformOfFintype (BitString k))
        (msg a.2.1, a.2.2.1.1) a.2.2.2 (cont a.1 a.2.1 none) (cache a.2.1)).map
        (fun out1 => (a.1, a.2.1, out1))
      simp only [PMF.map_comp, Function.comp_def] at hpost
      exact hpost.mono (outerMeasure_entry_le_lookup_isSome _ _)
  have hbound : (src.bind err) true ≤
      R / (q : ℝ≥0∞) ^ n +
        ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2) := by
    simpa only [src, err, entryToPair, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map, PMF.bind_const, Function.comp_def] using
      counterfactual_hit_le n m k q γ β R hγ H S T msg cache
        (fun A h => cont A h none) (fun A h hh => hcont A h none hh)
  unfold lyubashevskySignVisibleSim
  rw [← hsim]
  simpa only [pmf_norm, lyubashevskySignVisibleProg, src, f, g, PMF.map] using hc.mono hbound

/-- Simulating all `K` signing attempts without the secret key.
Each attempt samples a uniform challenge and runs `lyubashevskySimulate`.
On the first non-abort transcript, it prepends that accepted transcript to the cache and halts.
If all `K` attempts abort, it returns `none` with the unmodified cache. -/
noncomputable def lyubashevskySimAttempts {M : Type} (n m k q γ β : ℕ) [NeZero q]
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (T : Matrix (Fin n) (Fin k) (ZMod q)) (msg : M) :
    (K : ℕ) → List ((M × (Fin n → ZMod q)) × BitString k) →
    PMF (Option ((Fin n → ZMod q) × (Fin m → ℤ)) × List ((M × (Fin n → ZMod q)) × BitString k))
  | 0, cache => pure (none, cache)
  | K + 1, cache => do
      let c ← PMF.uniformOfFintype (BitString k)
      let view ← lyubashevskySimulate n m k q γ β (A, T) c
      match view with
      | some sig => pure (some sig, ((msg, sig.1), c) :: cache)
      | none => lyubashevskySimAttempts n m k q γ β A T msg K cache

/-- The `K`-attempt programmed signing hybrid with a visible oracle continuation.
It executes `K` signing attempts with fresh uniform challenges programmed into the random oracle,
prepending each attempted hash point even on abort, and returns the first success (or `none`).
The continuation `cont` receives the optional signature and runs with the resulting cache; query
bounds on `cont` are imposed by the simulation theorems rather than this definition. -/
noncomputable def lyubashevskySignAttemptsVisibleProg {Ω M α : Type} [DecidableEq M]
    (n m k q γ β K : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × Ω × α) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
  let h ← H A
  let out ← (iid ((lyubashevsky n m k q γ β).commit (S h) (A, T A h)) K).bind fun coins =>
    (interpret (m := StateT (List ((M × (Fin n → ZMod q)) × BitString k)) PMF)
      (fun point curCache => (PMF.uniformOfFintype (BitString k)).map
        fun c => (c, (point, c) :: curCache))
      (fiatShamirAbortSign (lyubashevsky n m k q γ β)
        (S h, (A, T A h)) (msg h) K coins)).run (cache h)
  let res ← (interpret (oracle (BitString k)) (cont A h out.1)).run out.2
  return (A, h, res.1)

/-- The `K`-attempt simulated signing experiment with a visible oracle continuation.
It simulates up to `K` attempts using `lyubashevskySimulate`, caching only the first accepted
transcript. The continuation `cont` receives the optional simulated signature and runs with the
resulting cache; query bounds on `cont` are imposed by the simulation theorems. -/
noncomputable def lyubashevskySignAttemptsVisibleSim {Ω M α : Type} [DecidableEq M]
    (n m k q γ β K : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × Ω × α) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))
  let h ← H A
  let out ← lyubashevskySimAttempts n m k q γ β A (T A h) (msg h) K (cache h)
  let res ← (interpret (oracle (BitString k)) (cont A h out.1)).run out.2
  return (A, h, res.1)

/-- With zero attempts, the programmed hybrid and simulation are identically distributed. -/
theorem lyubashevskySignAttemptsVisibleProg_zero_eq_sim {Ω M α : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    lyubashevskySignAttemptsVisibleProg n m k q γ β 0 H S T msg cache cont =
    lyubashevskySignAttemptsVisibleSim n m k q γ β 0 H T msg cache cont := by
  dsimp only [lyubashevskySignAttemptsVisibleProg, lyubashevskySignAttemptsVisibleSim]
  simp only [pmf_norm, iid, fiatShamirAbortSign, run_interpret_pure, lyubashevskySimAttempts]

/-- Simulating one attempt agrees with the single-attempt visible simulator. -/
theorem lyubashevskySignAttemptsVisibleSim_one_eq {Ω M α : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    lyubashevskySignAttemptsVisibleSim n m k q γ β 1 H T msg cache cont =
    lyubashevskySignVisibleSim n m k q γ β H T msg cache cont := by
  simp only [lyubashevskySignAttemptsVisibleSim, lyubashevskySignVisibleSim,
    lyubashevskySimAttempts, pmf_norm]
  peel_binds A h c view
  rcases view with _ | ⟨u, z⟩ <;> simp

/-- The one-attempt programmed hybrid agrees with the single-attempt programmed signer. -/
theorem lyubashevskySignAttemptsVisibleProg_one_eq {Ω M α : Type} [DecidableEq M]
    (n m k q γ β : ℕ) [NeZero q]
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α) :
    lyubashevskySignAttemptsVisibleProg n m k q γ β 1 H S T msg cache cont =
    lyubashevskySignVisibleProg n m k q γ β H S T msg cache cont := by
  dsimp only [lyubashevskySignAttemptsVisibleProg, lyubashevskySignVisibleProg]
  peel_binds A h
  rw [fiatShamirAbortSign_run_succ (K := 0)]
  simp only [interp_norm, pmf_norm, iid, fiatShamirAbortSign, interpret_pure, StateT.run_pure,
    PMF.map]
  simp only [StateT.run, PMF.bind_bind, PMF.pure_bind]
  peel_binds coin c
  cases (lyubashevsky n m k q γ β).respond (S h) (A, T A h) coin.2 c <;> rfl

/-- For one attempt, the multi-attempt simulation bridge recovers the single-attempt bridge. -/
public theorem closeTo_lyubashevskySignAttempts_simulate_one
    {Ω M α : Type} [DecidableEq M]
    (n m k q η γ β R : ℕ) [Fact q.Prime] (hγ : 2 * γ < q) (hβ : β ≤ γ) (hη : k * η ≤ β)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation η (S h) (A, T A h))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α)
    (hcont : ∀ A h sig, h ∈ (H A).support → IsQueryBounded (cont A h sig) R) :
    CloseTo
      (lyubashevskySignAttemptsVisibleProg n m k q γ β 1 H S T msg cache cont)
      (lyubashevskySignAttemptsVisibleSim n m k q γ β 1 H T msg cache cont)
      (R / (q : ℝ≥0∞) ^ n +
        ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2)) := by
  rw [lyubashevskySignAttemptsVisibleProg_one_eq, lyubashevskySignAttemptsVisibleSim_one_eq]
  exact closeTo_lyubashevskySign_simulate n m k q η γ β R hγ hβ hη H S T hvalid msg cache
    cont hcont

/-- Visible signing simulation for `K ≤ 1` under an `R`-query continuation, reducing `K = 0` and
`K = 1` to the single-attempt bridge; the `K ≥ 2` induction remains open (#2798). -/
public theorem closeTo_lyubashevskySignAttempts_simulate_le_one {Ω M α : Type} [DecidableEq M]
    (n m k q η γ β K R : ℕ) [Fact q.Prime] (hγ : 2 * γ < q) (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hK : K ≤ 1)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation η (S h) (A, T A h))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (cont : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) →
      OracleComp (fun _ : M × (Fin n → ZMod q) => BitString k) α)
    (hcont : ∀ A h sig, h ∈ (H A).support → IsQueryBounded (cont A h sig) R) :
    CloseTo
      (lyubashevskySignAttemptsVisibleProg n m k q γ β K H S T msg cache cont)
      (lyubashevskySignAttemptsVisibleSim n m k q γ β K H T msg cache cont)
      (∑ j ∈ Finset.range K, ((R + K - 1 - j : ℝ≥0∞) / (q : ℝ≥0∞) ^ n +
        ENNReal.ofReal (Real.sqrt ((q : ℝ) ^ n / ((2 * γ + 1 : ℕ) : ℝ) ^ m) / 2))) := by
  rcases K with _ | _ | K
  · simp [lyubashevskySignAttemptsVisibleProg_zero_eq_sim]
  · simpa [ENNReal.add_sub_cancel_right] using closeTo_lyubashevskySignAttempts_simulate_one
      n m k q η γ β R hγ hβ hη H S T hvalid msg cache cont hcont
  · omega

/-- When the continuation makes zero oracle queries, the `K = 1` programmed signing hybrid and
simulated signing experiment agree in distribution. -/
public theorem lyubashevskySignAttemptsVisibleProg_eq_sim_of_pure_one {Ω M α : Type} [DecidableEq M]
    (n m k q η γ β : ℕ) [Fact q.Prime] (hβ : β ≤ γ) (hη : k * η ≤ β)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation η (S h) (A, T A h))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (f : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) → α) :
    lyubashevskySignAttemptsVisibleProg n m k q γ β 1 H S T msg cache
        (fun A h sig => pure (f A h sig)) =
      lyubashevskySignAttemptsVisibleSim n m k q γ β 1 H T msg cache
        (fun A h sig => pure (f A h sig)) := by
  rw [lyubashevskySignAttemptsVisibleProg_one_eq, lyubashevskySignAttemptsVisibleSim_one_eq]
  exact lyubashevskySignVisibleProg_eq_sim_of_pure n m k q η γ β hβ hη H S T hvalid msg cache f

/-- When the continuation makes zero oracle queries, the `K ≤ 1` programmed signing hybrid and
simulated signing experiment agree in distribution. -/
public theorem lyubashevskySignAttemptsVisibleProg_eq_sim_of_pure_le_one
    {Ω M α : Type} [DecidableEq M]
    (n m k q η γ β K : ℕ) [Fact q.Prime] (hβ : β ≤ γ) (hη : k * η ≤ β)
    (hK : K ≤ 1)
    (H : Matrix (Fin n) (Fin m) (ZMod q) → PMF Ω)
    (S : Ω → Matrix (Fin m) (Fin k) ℤ)
    (T : Matrix (Fin n) (Fin m) (ZMod q) → Ω → Matrix (Fin n) (Fin k) (ZMod q))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation η (S h) (A, T A h))
    (msg : Ω → M) (cache : Ω → List ((M × (Fin n → ZMod q)) × BitString k))
    (f : Matrix (Fin n) (Fin m) (ZMod q) → Ω →
      Option ((Fin n → ZMod q) × (Fin m → ℤ)) → α) :
    lyubashevskySignAttemptsVisibleProg n m k q γ β K H S T msg cache
        (fun A h sig => pure (f A h sig)) =
      lyubashevskySignAttemptsVisibleSim n m k q γ β K H T msg cache
        (fun A h sig => pure (f A h sig)) := by
  rcases K with _ | _ | K
  · exact lyubashevskySignAttemptsVisibleProg_zero_eq_sim n m k q γ β H S T msg cache _
  · exact lyubashevskySignAttemptsVisibleProg_eq_sim_of_pure_one n m k q η γ β hβ hη H S T
      hvalid msg cache f
  · omega

end Simulation

end Cslib.Crypto.Protocols.SigmaProtocol

end
