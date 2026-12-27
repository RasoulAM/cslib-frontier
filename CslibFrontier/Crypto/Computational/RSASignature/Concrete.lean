/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.RSASignature
public import CslibFrontier.Crypto.Computational.RSASignatureAttacks
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security bounds and separations for RSA signatures

Concrete security bounds, query-budgeted reductions, and sharp forgery separations over
`Cslib.Crypto.rsaSignature` and `Cslib.Crypto.unhashedRSASignature` (`#4088`).

## Original concrete bounds and reductions

Not endpoint theorems from `[BonehShoup2023]`:

1. **Keyed EUF-CMA domain-map transfer (`rsaSignatureEufCmaGame`, `rsaSignatureMapForger`):**
   Precomposing `H₁ : M₁ → ℕ` with `f : M₂ → M₁` forwards queries via `rsaSignatureMapForger f A`,
   splitting EUF-CMA success into base forgery against `H₁` plus an explicit `f`-collision event
   `rsaDigestMapCollisionGame` (`succProbability_rsaSignatureEufCmaGame_comp_le_add`), preserving
   query budgets (`isQueryBounded_rsaSignatureMapForger`), certifying logged execution against a
   strict-PPT signer for oracle-PPT word forgers (`isPPTOn_runLogWith_rsaSignatureMapForger`), and
   vanishing on collisions when `f` is injective (`rsaDigestMapCollisionGame_of_injective`).
2. **Random-target `0`-query `RSAOneWay` reduction (`rsaRandomTargetCmaGame`):**
   Against a challenger-sampled uniform challenge `m₀ : Fin desc.modulus` for
   `unhashedRSASignature`, any `0`-query adversary reduces with factor `1` to `rsaInversionGame`
   (`succProbability_rsaRandomTargetCmaGame_le_of_isQueryBounded_zero`), giving asymptotic
   `0`-query random-target unforgeability under `RSAOneWay`
   (`RSAOneWay.negligible_rsaRandomTargetCmaGame_of_isQueryBounded_zero`, certified via
   `isPPT_zeroQueryRandomTargetToRSAInverter`).

## Lifted `[BonehShoup2023]` §§13.3, 13.6 attacks

* `Cslib.Crypto.succProbability_rsaSignatureEufCmaGame_multiplicative_eq_one`: lifts the `2`-query
  fixed-key multiplicative attack `rsaMultiplicativeForger` (`[BonehShoup2023]`, p. 547,
  equation (13.9)) to `rsaSignatureEufCmaGame gen H` (`= 1`).
* `Cslib.Crypto.succProbability_rsaRandomTargetCmaGame_blindSubOne_eq_one`,
  `Cslib.Crypto.succProbability_rsaRandomTargetCmaGame_uniformUnit_eq`: lift `1`-query blinding via
  `rsaRandomTargetBlindForger` (wrapping `unhashedRSAUniversalForger`, `[BonehShoup2023]`, p. 537,
  equation (13.4)) to exact probabilities `1` (`r = pk.N - 1`) and `1 - (desc.modulus : ℝ≥0)⁻¹`
  (uniform unit `r ∈ (ZMod desc.modulus)ˣ`).

## Main definitions

* `Cslib.Crypto.rsaSignatureEufCmaGame`, `Cslib.Crypto.rsaSignatureMapForger`,
  `Cslib.Crypto.rsaDigestMapCollisionGame`: keyed RSA EUF-CMA game, query-forwarding adapter, and
  distinct-message `f`-collision event.
* `Cslib.Crypto.rsaRandomTargetCmaGame`, `Cslib.Crypto.rsaRandomTargetWithinQueries`,
  `Cslib.Crypto.zeroQueryRandomTargetToRSAInverter`: random-target CMA game, external query budget,
  and `0`-query RSA inversion reduction.
* `Cslib.Crypto.rsaRandomTargetBlindForger`: `1`-query random-target blinding attacker.

## Main results

* `Cslib.Crypto.isQueryBounded_rsaSignatureMapForger`,
  `Cslib.Crypto.isPPTOn_runLogWith_rsaSignatureMapForger`,
  `Cslib.Crypto.rsaDigestMapCollisionGame_of_injective`,
  `Cslib.Crypto.succProbability_rsaSignatureEufCmaGame_comp_le_add`: query-budget preservation,
  logged strict-PPT certificate for oracle-PPT word forgers, and concrete hash-then-sign EUF-CMA
  domain-map transfer.
* `Cslib.Crypto.succProbability_rsaSignatureEufCmaGame_multiplicative_eq_one`: keyed `2`-query
  multiplicative break.
* `Cslib.Crypto.succProbability_rsaRandomTargetCmaGame_le_of_isQueryBounded_zero`,
  `Cslib.Crypto.isPPT_zeroQueryRandomTargetToRSAInverter`,
  `Cslib.Crypto.RSAOneWay.negligible_rsaRandomTargetCmaGame_of_isQueryBounded_zero`: concrete and
  asymptotic `0`-query random-target security from RSA one-wayness.
* `Cslib.Crypto.isQueryBounded_rsaRandomTargetBlindForger`,
  `Cslib.Crypto.succProbability_rsaRandomTargetCmaGame_blindSubOne_eq_one`,
  `Cslib.Crypto.succProbability_rsaRandomTargetCmaGame_uniformUnit_eq`: sharp `1`-query blinding
  separations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 13.1,
  13.3, and 13.6 (pp. 528–537, 547).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal ENNReal

section HashThenSignReduction

/-! ### Keyed RSA EUF-CMA game and domain-map transfer -/

/-- Keyed EUF-CMA game for `rsaSignature` under RSA key generator `gen : RSAGen` and digest map
`H : M → ℕ`, running `A n` against `(rsaSignature desc H).eufCmaExperiment`. -/
@[expose] noncomputable def rsaSignatureEufCmaGame {M : Type} [DecidableEq M]
    (gen : RSAGen) (H : M → ℕ)
    (A : ℕ → Signature.Forger RSAPublicKey M ℕ) (n : ℕ) : Game := do
  let desc ← gen n
  ProbComp.eval ((rsaSignature desc H).eufCmaExperiment (A n))

/-- Translate an `M₂`-forger `A` along a digest/message map `f : M₂ → M₁`, forwarding each query
`m₂` as `f m₂` via `ProbOracleComp.simulate` and mapping the final candidate `(m₂*, σ*)` to
`(f m₂*, σ*)`. -/
@[expose] def rsaSignatureMapForger {M₁ M₂ : Type} (f : M₂ → M₁)
    (A : Signature.Forger RSAPublicKey M₂ ℕ) : Signature.Forger RSAPublicKey M₁ ℕ :=
  fun pk =>
    Prod.map f id <$> ProbOracleComp.simulate (fun m => ProbOracleComp.query (f m)) (A pk)

/-- Forwarding signing queries along `f` preserves the external query bound `q`. -/
theorem isQueryBounded_rsaSignatureMapForger {M₁ M₂ : Type} (f : M₂ → M₁)
    (A : Signature.Forger RSAPublicKey M₂ ℕ) (pk : RSAPublicKey) {q : ℕ}
    (hA : (A pk).IsQueryBounded q) :
    (rsaSignatureMapForger f A pk).IsQueryBounded q :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (hA.simulate fun _ => ProbOracleComp.IsQueryBounded.query _)

open Turing.MultiTapeTM in
/-- Running `rsaSignatureMapForger f` on the typed adaptation `c.adapt (W (n g, ·))` of an
oracle-PPT word forger `W` against a strict-PPT signing oracle `sign g` (for example
`(rsaSignature desc H).sign desc`) is uniformly strict PPT whenever `c`'s decoder and reply
encoder, `f`, `n`, and `pk` are computable in polynomial time. -/
theorem isPPTOn_runLogWith_rsaSignatureMapForger
    {M₁ M₂ γ : Type}
    {encγ : γ ↪ List Bool} {enc₁ : M₁ ↪ List Bool} {enc₂ : M₂ ↪ List Bool}
    (c : OracleCodec Unit M₂ (fun _ => ℕ))
    (hdecode : ComputableInPolyTime c.decodeQuery
      (encProd encUnit encBits) (encSilentOption enc₂))
    (hencodeReply : ComputableInPolyTime (fun p : M₂ × ℕ => c.encodeReply p.1 p.2)
      (encProd enc₂ encNat) encBits)
    {W : ℕ × RSAPublicKey → FunctionOracleComp Unit (M₂ × ℕ)}
    (hW : IsOraclePPTOn (encProd encUnary encRSAPublicKey) (encProd enc₂ encNat) W)
    {f : M₂ → M₁} (hf : ComputableInPolyTime f enc₂ enc₁)
    {n : γ → ℕ} (hn : ComputableInPolyTime n encγ encUnary)
    {pk : γ → RSAPublicKey} (hpk : ComputableInPolyTime pk encγ encRSAPublicKey)
    {sign : γ → M₁ → ProbComp ℕ}
    (hsign : IsPPTOn (encProd encγ enc₁) encNat fun p => sign p.1 p.2) :
    IsPPTOn encγ (encProd (encProd enc₁ encNat) (encList (encProd enc₁ encNat)))
      fun g =>
        (rsaSignatureMapForger f (fun pk' => c.adapt (W (n g, pk'))) (pk g)).runLogWith
          (Signer.ofSign sign g) := by
  let handler : γ × (Unit × List Bool) × List (M₁ × ℕ) →
      ProbComp (List Bool × List (M₁ × ℕ)) := fun x =>
    (c.decodeQuery x.2.1).elim (return ([], x.2.2)) fun m => do
      let sig ← sign x.1 (f m)
      return (c.encodeReply m sig, (f m, sig) :: x.2.2)
  have hhandler : IsPPTOn (encHandlerCall encγ encUnit (encList (encProd enc₁ encNat)))
      (encProd encBits (encList (encProd enc₁ encNat))) handler := by realize_ppt
  obtain ⟨cd, dd, hdecLen⟩ := hdecode.isPPTOn.length_le
  obtain ⟨cf, df, hfLen⟩ := hf.isPPTOn.length_le
  obtain ⟨cs, ds, hsigLen⟩ := hsign.length_le
  let qBound (w : List Bool) := cd * (2 * (encUnit ()).length + 1 + w.length + 1) ^ dd
  let fBound (w : List Bool) := cf * (qBound w + 1) ^ df
  let entryBound (g : γ) (w : List Bool) :=
    2 * fBound w + 1 + cs * (2 * (encγ g).length + 1 + fBound w + 1) ^ ds
  have hrun : IsPPTOn encγ (encProd (encProd enc₂ encNat) (encList (encProd enc₁ encNat)))
      fun g => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          fun req revLog => handler (g, req, revLog)) (W (n g, pk g))).run [] := by
    refine hW.run_interpret_preprocess_of_cons_le (hn.prod hpk) hhandler (by realize_ppt)
      (entryBound := entryBound) (by growth_poly) fun g req revLog result hresult => ?_
    dsimp only [handler] at hresult
    cases hm : c.decodeQuery req with
    | none => simp only [hm, Option.elim_none] at hresult; supp_cases hresult; exact Or.inl rfl
    | some m =>
      simp only [hm, Option.elim_some] at hresult
      supp_cases hresult with ⟨sig, hsig, rfl⟩
      have hdm : (enc₂ m).length ≤ qBound req.2 := by
        have hlen := hdecLen req (c.decodeQuery req) (by simp)
        rcases req with ⟨⟨⟩, w⟩
        rw [hm, encSilentOption_some] at hlen
        exact Nat.le_trans (Nat.le_succ _) (hlen.trans (Nat.mul_le_mul_left cd
          (Nat.pow_le_pow_left (by rw [length_encProd, encBits_apply]) dd)))
      have hfm : (enc₁ (f m)).length ≤ fBound req.2 := (hfLen m (f m) (by simp)).trans
        (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (Nat.succ_le_succ hdm) df))
      have hsigL : (encNat sig).length ≤
          cs * (2 * (encγ g).length + 1 + fBound req.2 + 1) ^ ds :=
        (hsigLen (g, f m) sig hsig).trans (Nat.mul_le_mul_left cs
          (Nat.pow_le_pow_left (Nat.succ_le_succ (by enc_len [hfm])) ds))
      refine Or.inr ⟨(f m, sig), rfl, ?_⟩
      dsimp only [entryBound]
      enc_len [hfm, hsigL]
  refine (hrun.map_with (f := fun _ p => ((f p.1.1, p.1.2), p.2.reverse))
    (by realize_ppt)).congr fun g => ?_
  have hsigner : Signer.ofSign sign g = fun _ m => some (sign g m) :=
    funext fun _ => funext fun _ => Signer.ofSign_apply _ _ _ _
  rw [rsaSignatureMapForger, ProbOracleComp.runLogWith_map, ProbComp.eval_map, hsigner,
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog_simulate_query,
    ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
  have hmap : ((ProbComp.eval ((c.adapt (W (n g, pk g))).runLog fun q => sign g (f q))).map
        fun (p : (M₂ × ℕ) × List (M₂ × ℕ)) => (p.1, (p.2.map (Prod.map f id)).reverse)) =
      ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k)) fun req revLog => handler (g, req, revLog))
          (W (n g, pk g))).run []) := by
    rw [ProbOracleComp.runLog, ProbOracleComp.runState, ProbOracleComp.eval_run_interpret,
      ProbOracleComp.eval_run_interpret, OracleCodec.interpret_adapt]
    refine ProbOracleComp.run_interpret_map_state
      (oracle := c.functionOracle fun q seen =>
        ProbComp.eval ((fun reply => (reply, seen ++ [(q, reply)])) <$> sign g (f q)))
      (oracle' := fun req s => ProbComp.eval (handler (g, req, s)))
      (fun log => (log.map (Prod.map f id)).reverse) (fun req log => ?_) (W (n g, pk g)) []
    dsimp only [OracleCodec.functionOracle, handler]
    cases hd : c.decodeQuery req with
    | none =>
      simp only [Option.elim_none, ProbComp.eval_pure]
      change PMF.map _ (PMF.pure ([], log)) = _; rw [PMF.pure_map]
    | some m =>
      simp only [Option.elim_some, ProbComp.eval_bind, ProbComp.eval_pure]
      dsimp only [Functor.map, StateT.map]
      rw [PMF.monad_bind_eq_bind, PMF.map_bind]
      change ((ProbComp.eval ((fun reply => (reply, log ++ [(m, reply)])) <$>
          sign g (f m))).bind _) = _
      rw [ProbComp.eval_map, PMF.bind_map]
      exact congrArg _ (funext fun sig => by
        simp [PMF.monad_pure_eq_pure, PMF.pure_map, List.map_append, List.reverse_append])
  rw [← hmap, PMF.map_comp]
  exact congrArg (fun k => PMF.map k _) (funext fun p => by simp [Prod.map])

/-- Explicit distinct-message `f`-collision event extracted from an adaptive EUF-CMA run of `A`
against `rsaSignature desc (H ∘ f)`: `A` outputs a fresh message `m* ∉ queried` whose mapped
message `f m*` collides with `f m` for some queried message `m ∈ queried`. -/
@[expose] noncomputable def rsaDigestMapCollisionGame {M₁ M₂ : Type} [DecidableEq M₁]
    [DecidableEq M₂] (gen : RSAGen) (H : M₁ → ℕ) (f : M₂ → M₁)
    (A : ℕ → Signature.Forger RSAPublicKey M₂ ℕ) (n : ℕ) : Game := do
  let desc ← gen n
  let ((m, σ), log) ← ProbComp.eval ((A n desc.publicKey).runLogWith
    (Signer.ofSign (rsaSignature desc (H ∘ f)).sign desc))
  return freshMessage m σ log && decide (f m ∈ (log.map Prod.fst).map f)

/-- When `f` is injective, `rsaDigestMapCollisionGame` has exact probability `0`. -/
theorem rsaDigestMapCollisionGame_of_injective {M₁ M₂ : Type} [DecidableEq M₁] [DecidableEq M₂]
    (gen : RSAGen) (H : M₁ → ℕ) {f : M₂ → M₁} (hf : Function.Injective f)
    (A : ℕ → Signature.Forger RSAPublicKey M₂ ℕ) (n : ℕ) :
    rsaDigestMapCollisionGame gen H f A n = PMF.pure false := by
  refine Game.succProbability_eq_zero_iff.mp
    (Game.succProbability_eq_zero_of_support fun b hb => ?_)
  supp_cases hb [rsaDigestMapCollisionGame] with ⟨_, _, ⟨⟨m, _⟩, log⟩, _, rfl⟩
  simp [freshMessage, hf.eq_iff]

/-- Pointwise EUF-CMA success probability union bound for `H ∘ f`: any forgery against
`rsaSignature desc (H ∘ f)` is either a fresh forgery against `rsaSignature desc H` via
`rsaSignatureMapForger f`, or a distinct `f`-collision in `rsaDigestMapCollisionGame`. -/
theorem succProbability_rsaSignatureEufCmaGame_comp_le_add {M₁ M₂ : Type} [DecidableEq M₁]
    [DecidableEq M₂] (gen : RSAGen) (H : M₁ → ℕ) (f : M₂ → M₁)
    (A : ℕ → Signature.Forger RSAPublicKey M₂ ℕ) (n : ℕ) :
    Game.succProbability (rsaSignatureEufCmaGame gen (H ∘ f) A n) ≤
      Game.succProbability
        (rsaSignatureEufCmaGame gen H (fun k => rsaSignatureMapForger f (A k)) n) +
      Game.succProbability (rsaDigestMapCollisionGame gen H f A n) := by
  unfold rsaSignatureEufCmaGame rsaDigestMapCollisionGame
  refine Game.succProbability_bind_le_add_on_support (gen n) fun desc _ => ?_
  have hle :
      ProbComp.eval ((rsaSignature desc (H ∘ f)).eufCmaExperiment (A n)) true ≤
        ProbComp.eval ((rsaSignature desc H).eufCmaExperiment
          (rsaSignatureMapForger f (A n))) true +
        (ProbComp.eval ((A n desc.publicKey).runLogWith
            (Signer.ofSign (rsaSignature desc (H ∘ f)).sign desc)) >>= fun p =>
          PMF.pure (freshMessage p.1.1 p.1.2 p.2 &&
            decide (f p.1.1 ∈ (p.2.map Prod.fst).map f))) true := by
    have hsigner {M' : Type} (H' : M' → ℕ) :
        Signer.ofSign (rsaSignature desc H').sign desc =
          fun _ m => some ((rsaSignature desc H').sign desc m) := by
      funext _ _; exact Signer.ofSign_apply _ _ _ _
    have hmap : ProbComp.eval ((rsaSignatureMapForger f (A n) desc.publicKey).runLogWith
          (Signer.ofSign (rsaSignature desc H).sign desc)) =
        (ProbComp.eval ((A n desc.publicKey).runLogWith
          (Signer.ofSign (rsaSignature desc (H ∘ f)).sign desc))).map
            (fun p => (Prod.map f id p.1, p.2.map (Prod.map f id))) := by
      rw [rsaSignatureMapForger, ProbOracleComp.runLogWith_map, ProbComp.eval_map,
        hsigner H, ProbOracleComp.runLogWith_some, ProbOracleComp.runLog_simulate_query,
        hsigner (H ∘ f), ProbOracleComp.runLogWith_some, ProbComp.eval_map, PMF.map_comp]
      rfl
    have hkey {M' : Type} (H' : M' → ℕ) :
        (rsaSignature desc H').keyGen = pure (desc.publicKey, desc) := rfl
    simp only [forgeExperiment, hkey, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    rw [hmap, PMF.bind_map]
    simp only [PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun ⟨⟨m, σ⟩, log⟩ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, freshMessage, PMF.pure_apply]
    have hveq : (rsaSignature desc H).verify desc.publicKey (f m) σ =
        (rsaSignature desc (H ∘ f)).verify desc.publicKey m σ := by
      simp [rsaSignature]
    have hlog : (log.map (Prod.map f id)).map Prod.fst = log.map (f ∘ Prod.fst) := by
      simp [List.map_map, Function.comp_def]
    rw [hveq, hlog]
    by_cases hv : (rsaSignature desc (H ∘ f)).verify desc.publicKey m σ = true
    · by_cases hm : m ∈ log.map Prod.fst <;>
        by_cases hfm : f m ∈ log.map (f ∘ Prod.fst) <;>
        simp [hv, hm, hfm]
    · simp [hv]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Under any `gen : RSAGen` whose supported keys satisfy `H m₃ ≡ H m₁ * H m₂ [MOD desc.modulus]`
with `m₃ ≠ m₁` and `m₃ ≠ m₂`, the `2`-query multiplicative forger `rsaMultiplicativeForger`
achieves exact probability `1` in `rsaSignatureEufCmaGame gen H`. -/
theorem succProbability_rsaSignatureEufCmaGame_multiplicative_eq_one {M : Type} [DecidableEq M]
    (gen : RSAGen) (H : M → ℕ) (n : ℕ) {m₁ m₂ m₃ : M}
    (hH : ∀ desc ∈ (gen n).support, H m₃ ≡ H m₁ * H m₂ [MOD desc.modulus])
    (h₁ : m₃ ≠ m₁) (h₂ : m₃ ≠ m₂) :
    Game.succProbability
        (rsaSignatureEufCmaGame gen H (fun _ pk => rsaMultiplicativeForger pk m₁ m₂ m₃) n) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [rsaSignatureEufCmaGame] with ⟨desc, hdesc, hb⟩
  simpa [eval_eufCmaExperiment_rsaMultiplicativeForger desc H (hH desc hdesc) h₁ h₂] using hb

end HashThenSignReduction

section RandomTargetSecurityAndBlinding

/-! ### Random-target `0`-query `RSAOneWay` reduction vs. `1`-query blinding -/

/-- Random-target forgery game on `unhashedRSASignature`: sample `desc ← gen n` and a uniform
challenge `m₀ : Fin desc.modulus`, run `A n desc.publicKey m₀` with a signing oracle for
`unhashedRSASignature desc`, and accept iff `σ` verifies on `m₀` and `m₀` was never queried. -/
@[expose] noncomputable def rsaRandomTargetCmaGame (gen : RSAGen)
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ)
    (n : ℕ) : Game := do
  let desc ← gen n
  let m₀ ← PMF.uniformOfFintype (Fin desc.modulus)
  let (σ, log) ← ProbComp.eval ((A n desc.publicKey m₀).runLogWith
    (Signer.ofSign (unhashedRSASignature desc).sign desc))
  return (unhashedRSASignature desc).verify desc.publicKey m₀ σ && freshMessage m₀ σ log

/-- Pathwise external query-count budget `q` for random-target oracle adversaries `A n`. -/
@[expose] def rsaRandomTargetWithinQueries (n q : ℕ)
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ) : Prop :=
  ∀ (pk : RSAPublicKey) (m₀ : Fin pk.N), (A n pk m₀).IsQueryBounded q

/-- Key-only `RSAInverter` extracted by answering every signing query of `A` with `0`. -/
@[expose] def zeroQueryRandomTargetToRSAInverter
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ) :
    RSAInverter :=
  fun n pk m₀ =>
    (fun σ => (⟨σ % pk.N, Nat.mod_lt _ m₀.pos⟩ : Fin pk.N)) <$> (A n pk m₀).run fun _ => pure 0

/-- A `0`-query adversary against `rsaRandomTargetCmaGame` succeeds at most as often as
`zeroQueryRandomTargetToRSAInverter A` in `rsaInversionGame`. -/
theorem succProbability_rsaRandomTargetCmaGame_le_of_isQueryBounded_zero (gen : RSAGen)
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ)
    (n : ℕ) (hzero : rsaRandomTargetWithinQueries n 0 A) :
    Game.succProbability (rsaRandomTargetCmaGame gen A n) ≤
      Game.succProbability (rsaInversionGame gen (zeroQueryRandomTargetToRSAInverter A) n) := by
  unfold rsaRandomTargetCmaGame rsaInversionGame
  refine Game.succProbability_bind_mono_on_support (gen n) fun desc _ => ?_
  have hinner (m₀ : Fin desc.modulus) :
      (ProbComp.eval ((A n desc.publicKey m₀).runLogWith
          (Signer.ofSign (unhashedRSASignature desc).sign desc))).bind (fun out =>
        PMF.pure ((unhashedRSASignature desc).verify desc.publicKey m₀ out.1 &&
          freshMessage m₀ out.1 out.2)) =
        (ProbComp.eval ((A n desc.publicKey m₀).run fun _ => pure (0 : ℕ))).bind
          (PMF.pure ∘ fun σ => (unhashedRSASignature desc).verify desc.publicKey m₀ σ) := by
    rw [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_of_isQueryBounded_zero _
        (fun (_ : Fin desc.modulus) (s : List (Fin desc.modulus × ℕ)) =>
          ProbComp.eval (StateT.lift (pure (0 : ℕ)) s))
        (hzero desc.publicKey m₀) [],
      ← ProbOracleComp.eval_runState (O := fun _ => StateT.lift (pure (0 : ℕ))),
      ProbOracleComp.runState_lift, ProbComp.eval_map, PMF.bind_map]
    simp [freshMessage, Function.comp_def]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    inversionExperiment, zeroQueryRandomTargetToRSAInverter, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    Function.comp_def]
  rw [congrArg (PMF.uniformOfFintype (Fin desc.modulus)).bind (funext hinner),
    ← PMF.uniformOfFintype_bind_bijective (rsaEval_bijective_fin desc)
      (k := fun m₀ =>
        (ProbComp.eval ((A n desc.publicKey m₀).run fun _ => pure (0 : ℕ))).bind
          (PMF.pure ∘ fun σ => (unhashedRSASignature desc).verify desc.publicKey m₀ σ))
      fun _ => rfl]
  refine Game.succProbability_bind_mono_on_support _ fun x _ =>
    Game.succProbability_bind_mono_on_support _ fun σ _ => ?_
  by_cases hσ : (unhashedRSASignature desc).verify desc.publicKey (desc.publicKey.eval x) σ = true
  · have hv :=
      (rsaSignature_verify_iff desc Fin.val desc.publicKey (desc.publicKey.eval x) σ).mp hσ
    have hx : rsaEval desc.modulus desc.e (x : ℕ) < desc.modulus := (desc.publicKey.eval x).isLt
    have heq : desc.publicKey.eval ⟨σ % desc.modulus, Nat.mod_lt _ desc.modulus_pos⟩ =
        desc.publicKey.eval x :=
      Fin.ext (by simpa [RSAPublicKey.val_eval, Nat.mod_eq_of_lt hv.1,
        Nat.mod_eq_of_lt hx] using hv.2)
    simp [Game.succProbability, hσ, heq]
  · simp [Game.succProbability, hσ]

open Turing.MultiTapeTM in
/-- If running `A` with the constant-`0` signing oracle is strict PPT on `RSAInput`,
`zeroQueryRandomTargetToRSAInverter A` is a strict PPT `RSAInverter`. -/
theorem isPPT_zeroQueryRandomTargetToRSAInverter
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ)
    (hA : IsPPTOn encRSAInput encNat fun x =>
      (A x.secParam x.publicKey x.challenge).run fun _ => pure 0) :
    (zeroQueryRandomTargetToRSAInverter A).IsPPT := by
  refine (hA.map_with (f := fun x σ => σ % x.publicKey.N) (by realize_ppt)).congr fun x => ?_
  simp [zeroQueryRandomTargetToRSAInverter, Functor.map_map]

open Turing.MultiTapeTM in
/-- Under `RSAOneWay gen`, every `0`-query random-target forger whose oracle-less evaluation is
strict PPT on `encRSAInput` has negligible success probability in `rsaRandomTargetCmaGame`. -/
theorem RSAOneWay.negligible_rsaRandomTargetCmaGame_of_isQueryBounded_zero {gen : RSAGen}
    (hRSA : RSAOneWay gen)
    (A : ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ)
    (hzero : ∀ n, rsaRandomTargetWithinQueries n 0 A)
    (hA : IsPPTOn encRSAInput encNat fun x =>
      (A x.secParam x.publicKey x.challenge).run fun _ => pure 0) :
    Negligible fun n => Game.succProbability (rsaRandomTargetCmaGame gen A n) :=
  negligible_of_le (hRSA _ (isPPT_zeroQueryRandomTargetToRSAInverter A hA))
    fun n => succProbability_rsaRandomTargetCmaGame_le_of_isQueryBounded_zero gen A n (hzero n)

/-- Random-target `1`-query blinding attacker against `rsaRandomTargetCmaGame`: wraps
`unhashedRSAUniversalForger` from `RSASignatureAttacks.lean`, projecting the forged signature. -/
@[expose] def rsaRandomTargetBlindForger (pick : (pk : RSAPublicKey) → ProbComp ℕ) :
    ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ :=
  fun _ pk m => Prod.snd <$> unhashedRSAUniversalForger pk m (pick pk)

/-- `rsaRandomTargetBlindForger pick` makes at most `1` external signing query on every key and
target. -/
theorem isQueryBounded_rsaRandomTargetBlindForger (pick : (pk : RSAPublicKey) → ProbComp ℕ)
    (n : ℕ) :
    rsaRandomTargetWithinQueries n 1 (rsaRandomTargetBlindForger pick) := fun pk m =>
  (OracleComp.isCostBounded_map_iff Prod.snd _ _).mpr
    (isQueryBounded_unhashedRSAUniversalForger pk m (pick pk))

private theorem eval_targetBlindForger_eq_eufCmaExperiment (desc : RSADesc) (pick : ProbComp ℕ)
    (n : ℕ) (m₀ : Fin desc.modulus) :
    (ProbComp.eval ((rsaRandomTargetBlindForger (fun _ => pick) n desc.publicKey m₀).runLogWith
        (Signer.ofSign (unhashedRSASignature desc).sign desc)) >>= fun out =>
      PMF.pure ((unhashedRSASignature desc).verify desc.publicKey m₀ out.1 &&
        freshMessage m₀ out.1 out.2)) =
      ProbComp.eval ((unhashedRSASignature desc).eufCmaExperiment
        fun _ => unhashedRSAUniversalForger desc.publicKey m₀ pick) := by
  rw [rsaRandomTargetBlindForger, ProbOracleComp.runLogWith_map, ProbComp.eval_map,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  simp only [forgeExperiment, rsaSignature, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨a, b⟩, log⟩ hout => ?_
  have hfst : a = m₀ :=
    fst_mem_support_runLogWith_unhashedRSAUniversalForger desc m₀ pick hout
  subst hfst
  rfl

/-- With blinding factor `N - 1`, `rsaRandomTargetBlindForger` makes at most `1` query and breaks
`rsaRandomTargetCmaGame` with exact probability `1` for every `RSAGen`. -/
theorem succProbability_rsaRandomTargetCmaGame_blindSubOne_eq_one (gen : RSAGen) (n : ℕ) :
    Game.succProbability
        (rsaRandomTargetCmaGame gen (rsaRandomTargetBlindForger fun pk => pure (pk.N - 1)) n) =
      1 := by
  refine Game.succProbability_bind_eq_of_support _ fun desc _ =>
    Game.succProbability_bind_eq_of_support _ fun m₀ _ =>
      Game.succProbability_eq_one_iff.mpr <|
        (eval_targetBlindForger_eq_eufCmaExperiment desc (pure (desc.publicKey.N - 1)) n m₀).trans
          (eval_eufCmaExperiment_unhashedRSAUniversalForger_sub_one desc m₀)

/-- On any fixed key `desc`, `1`-query uniform-unit blinding (`rsaRandomTargetBlindForger`)
drawing `desc.unitResidue u` uniformly from `(ZMod desc.modulus)ˣ` achieves exact success
probability `1 - (desc.modulus : ℝ≥0)⁻¹` on `rsaRandomTargetCmaGame` (`< 1` non-trivial
regime). -/
theorem succProbability_rsaRandomTargetCmaGame_uniformUnit_eq (desc : RSADesc) (n : ℕ) :
    Game.succProbability
        (rsaRandomTargetCmaGame (fun _ => PMF.pure desc)
          (rsaRandomTargetBlindForger fun _ =>
            (fun u => (desc.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod desc.modulus)ˣ) n) =
      1 - (desc.modulus : ℝ≥0)⁻¹ := by
  let sampler := (fun u : (ZMod desc.modulus)ˣ => (desc.unitResidue u : ℕ)) <$>
    ProbComp.uniform (ZMod desc.modulus)ˣ
  let game := rsaRandomTargetCmaGame (fun _ => PMF.pure desc)
    (rsaRandomTargetBlindForger fun _ => sampler) n
  have hfalse : game false = (desc.modulus : ℝ≥0∞)⁻¹ := by
    simp only [game, rsaRandomTargetCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
    trans ∑' m₀ : Fin desc.modulus, (desc.modulus : ℝ≥0∞)⁻¹ *
      if Nat.Coprime (m₀ : ℕ) desc.modulus then (desc.modulus.totient : ℝ≥0∞)⁻¹ else 0
    · refine tsum_congr fun m₀ => congrArg ((desc.modulus : ℝ≥0∞)⁻¹ * ·) ?_
      have hev := congrFun (congrArg DFunLike.coe
        (eval_targetBlindForger_eq_eufCmaExperiment desc sampler n m₀)) false
      simp only [PMF.monad_bind_eq_bind, PMF.bind_apply] at hev ⊢
      rw [hev]
      split_ifs with hm
      · exact eval_eufCmaExperiment_unhashedRSAUniversalForger_uniform desc hm
      · rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_of_not_coprime desc hm sampler]
        simp
    · rw [ENNReal.tsum_mul_left, tsum_fintype, ← Finset.sum_filter
        (p := fun m₀ : Fin desc.modulus => Nat.Coprime (m₀ : ℕ) desc.modulus)
        (f := fun _ => (desc.modulus.totient : ℝ≥0∞)⁻¹)]
      have hcard :
          (Finset.univ.filter fun m₀ : Fin desc.modulus =>
            Nat.Coprime (m₀ : ℕ) desc.modulus).card = desc.modulus.totient := by
        rw [show (Finset.univ.filter fun m₀ : Fin desc.modulus =>
            Nat.Coprime (m₀ : ℕ) desc.modulus) = Finset.univ.image desc.unitResidue from by
          ext m₀; simpa [Set.mem_range] using (desc.mem_range_unitResidue_iff m₀).symm,
          Finset.card_image_of_injective _ desc.unitResidue_injective, Finset.card_univ,
          ZMod.card_units_eq_totient]
      have htot0 : (desc.modulus.totient : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr desc.modulus_pos).ne'
      rw [Finset.sum_const, nsmul_eq_mul, hcard,
        ENNReal.mul_inv_cancel htot0 (ENNReal.natCast_ne_top _), mul_one]
  have hsum : game true + (desc.modulus : ℝ≥0∞)⁻¹ = 1 :=
    hfalse ▸ PMF.apply_true_add_apply_false game
  ennreal_to_nnreal [Game.succProbability] at hsum
  exact eq_tsub_of_add_eq hsum

end RandomTargetSecurityAndBlinding

end Cslib.Crypto
