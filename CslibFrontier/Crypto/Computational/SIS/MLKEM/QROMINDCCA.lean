/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Correctness
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight

/-!
# Intermediate HHK17 `FO-notbot` QROM IND-CCA Bridge Step for Idealized K-PKE

This module is an **intermediate finite, uncertified query-complexity bridge step falling short of
FIPS 203 ML-KEM and `MLKEMTransform`**: it instantiates the HHK17 implicit-rejection `FO-notbot`
transform (`Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme`) over the idealized K-PKE core
(`CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE`, `toExplicitCoinPKE P`), combining its
core-noise decryption-failure bound (`CslibFrontier.Crypto.Computational.SIS.MLKEM.Correctness`)
with the semi-classical O2H `FO-notbot` QROM IND-CCA theorem
(`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`), after
[HofheinzHoevelmannsKiltz2017], [AHU2019], [AlmeidaEtAl2024], [AvanziEtAl2021], and [NISTFIPS203].

## Scope and model divergences from FIPS 203 ML-KEM and `MLKEMTransform`

* **Not FIPS 203 `FO-notbot_m` and no bridge to `MLKEMTransform`**: This module does **not** prove
  QROM IND-CCA security for FIPS 203 ML-KEM or for the repository's `MLKEMTransform`
  (`CslibFrontier/Crypto/Protocols/KEM/MLKEM.lean`: `kemKeyGen`, `kemEncaps`, `kemDecaps`).
  Specifically, `mlkemFOScheme P K` and `foQromGame` differ from FIPS 203 and `MLKEMTransform` in
  four transform-level respects:
  1. **Ciphertext-dependent key derivation (`K = H(m, c)` vs `(K, r) = G(m, H(ek))`)**: `foQromGame`
     and `decapsNotBotM` derive `K = H(m, c)` by hashing the ciphertext `c` into `K`, whereas FIPS
     203 and `MLKEMTransform.encapsWith`/`decapsWith` implement `FO-notbot_m`, deriving `(K, r) =
     G(m, H(ek))` jointly with `K` independent of `c`.
  2. **Shared fallback hash (`H(dk.fallback, c)` vs `J(dk.seed, c)`)**: `mlkemFOScheme P K` derives
     implicit-rejection keys via the same hash oracle `H(dk.fallback, c)` with `dk.fallback : Fin
     P.n → Bool`, whereas FIPS 203 and `MLKEMTransform` use a separate rejection oracle `J(dk.seed,
     c)` keyed by an independent 256-bit seed `dk.seed`.
  3. **No `H(ek)` public-key binding**: the coin oracle `G : (Fin P.n → Bool) → Coins P` omits
     `H(ek)` binding.
  4. **Non-uniform CBD-valued QROM oracle `G`**: `S.coinTable` is
     `PMF.pi (fun _ => ProbComp.eval (sampleCoins P))`, where `sampleCoins P` samples centered
     binomial vectors (`sampleVecCBD`/`samplePolyCBD`), so `G` itself is non-uniform CBD-valued
     rather than a uniform bit-string random oracle `G_bits : M → BitString L` (and the underlying
     `toExplicitCoinPKE P` uses an explicit uniform matrix `A` without XOF/PRF seed expansion,
     byte-level encodings, or Section 7 input checks; tracking `#5293`, `#4987`, `#5280`, `#5281`,
     `#5290`).
* **Adversary model**: `A : FOQromAdversary` makes at most `q = A.queryBound` coherent
  post-challenge queries to `(G, H, Decaps_≠c*)`. The bound is expressed directly in terms of
  `coreNoiseFailureProbability P T` and the keyless OW-CPA semi-classical finding probability
  `foQromFindProb`, leaving any certified quantum-circuit or PPT reduction from `foQromFindProb`
  to Decision Module-LWE and any direct `FO-notbot_m` / `MLKEMTransform` QROM reduction over
  uniform coin bits as future work (`#5293`).

## Main definitions

* `Cslib.Crypto.MLKEM.mlkemFOScheme`: HHK17 implicit-rejection `FO-notbot` KEM over idealized
  `toExplicitCoinPKE P` (not FIPS 203 `FO-notbot_m` / `MLKEMTransform`).

## Main results

* `Cslib.Crypto.MLKEM.mlkem_foQrom_advantage_le_semiclassical`: intermediate HHK17 `FO-notbot`
  QROM IND-CCA bound over `toExplicitCoinPKE P` in terms of `coreNoiseFailureProbability P T` and
  `foQromFindProb`.

## References

* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1-3.2.2 (`FO-notbot`).
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
* After [Almeida et al., *Formally Verifying Kyber, Episode V*][AlmeidaEtAl2024], §4.2, Fig. 3.
* After [R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation
  (version 3.02)*][AvanziEtAl2021], §§4.3-4.4.
* Background target (not matched by `FO-notbot` here): [NIST, *Module-Lattice-Based
  Key-Encapsulation Mechanism Standard*][NISTFIPS203], §§5-8.
-/

public section

namespace Cslib.Crypto.MLKEM

open Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
open Cslib.Probability
open scoped NNReal

/-- Intermediate HHK17 `FO-notbot` KEM wrapper over idealized `MLKEM.toExplicitCoinPKE P` with
uniform messages `Fin P.n → Bool` and uniform shared keys `K`. This instantiates HHK17 `FO-notbot`
(`K = H(m, c)`, shared `H(dk.fallback, c)` fallback, no `H(ek)` binding, non-uniform CBD-valued
`coinTable`) rather than FIPS 203 `FO-notbot_m` or `MLKEMTransform`. -/
@[expose] noncomputable def mlkemFOScheme (P : Params) [NeZero P.q] (K : Type)
    [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (PublicKey P) (SecretKey P) (Fin P.n → Bool)
      (Coins P) (Ciphertext P) K where
  pke := toExplicitCoinPKE P
  sampleMsg := ProbComp.uniform (Fin P.n → Bool)
  sampleKey := ProbComp.uniform K

/-- **Intermediate HHK17 `FO-notbot` QROM IND-CCA bound for idealized K-PKE (falling short of FIPS
203 ML-KEM and `MLKEMTransform`)**: for any valid noise budget `(T, B)` with
`T + scalarCompressionAllowance P ≤ B` and `4 * B + 2 < P.q`, the HHK17 `FO-notbot` QROM IND-CCA
advantage (`K = H(m, c)`, shared `H(dk.fallback, c)` fallback, non-uniform CBD-valued `G` without
`H(ek)` binding) of any `q`-query quantum adversary `A` against `mlkemFOScheme P K` is bounded in
terms of `coreNoiseFailureProbability P T` and `foQromFindProb`. -/
theorem mlkem_foQrom_advantage_le_semiclassical (P : Params) [NeZero P.q] {T B : ℕ}
    (hTB : T + scalarCompressionAllowance P ≤ B) (hB : 4 * B + 2 < P.q)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp (Coins P) K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (PublicKey P) (Fin P.n → Bool) (Ciphertext P) V W K) :
    (Game.advantage
      (foQromRealGame (mlkemFOScheme P K) step A)
      (foQromIdealGame (mlkemFOScheme P K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt ((2 : ℝ) ^ P.n) +
        8 * (A.queryBound : ℝ) * Real.sqrt (coreNoiseFailureProbability P T) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb (mlkemFOScheme P K) step A) := by
  have hbound := advantage_foQrom_le_semiclassical (mlkemFOScheme P K)
    (by simp [mlkemFOScheme])
    (deltaCorrect_coreNoiseFailureProbability P hTB hB) step A
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using hbound

/-! ### Inline Positive and Negative Witnesses -/

private local instance : NeZero mlkem512.q := ⟨by decide⟩

private abbrev toyParams : Params where
  n := 1
  q := 17
  k := 1
  η₁ := 1
  η₂ := 1
  du := 4
  dv := 4

private local instance : NeZero toyParams.q := ⟨by decide⟩

private abbrev singletonParams : Params where
  n := 0
  q := 17
  k := 1
  η₁ := 1
  η₂ := 1
  du := 4
  dv := 4

private local instance : NeZero singletonParams.q := ⟨by decide⟩

/-- Non-identity unitary response step on a 1-qubit `ZMod 2` register: flips the qubit via
`addStep (1 : ZMod 2)` on `FOQromResp.respH true` and acts as the identity otherwise. -/
private noncomputable def respHFlipStep {R : Type} :
    FOQromResp R Bool → (EuclideanSpace ℂ (ZMod 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod 2))
  | .respH true => addStep (1 : ZMod 2)
  | _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ZMod 2))

private theorem respHFlipStep_true_ne_refl {R : Type} :
    respHFlipStep (R := R) (.respH true) ≠
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ZMod 2)) := by
  intro h
  have h0 := congrArg (fun e => (e (ket (0 : ZMod 2))).ofLp 1) h
  simp only [respHFlipStep, addStep_apply, ket_apply] at h0
  change (if (1 : ZMod 2) - 1 = 0 then (1 : ℂ) else 0) = if (1 : ZMod 2) = 0 then 1 else 0 at h0
  norm_num at h0

/-- Positive `q = 1` witness on FIPS 203 `mlkem512` at noise budget `T = 727, B = 831` using the
non-identity 1-qubit unitary `respHFlipStep` on `V = ZMod 2`. -/
private example :
    open Classical in
    let A : FOQromAdversary (PublicKey mlkem512) (Fin mlkem512.n → Bool)
        (Ciphertext mlkem512) (ZMod 2) Unit Bool :=
      { alg := fun ch =>
          { queries := 1
            init := ket (FOQromQuery.hashH (fun _ => false) ch.ct, (0 : ZMod 2), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun ch =>
          {(FOQromQuery.hashH (fun _ => false) ch.ct, if ch.key then 1 else 0, ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    respHFlipStep (R := Coins mlkem512) (.respH true) ≠
        LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (ZMod 2)) ∧
      (Game.advantage
        (foQromRealGame (mlkemFOScheme mlkem512 Bool) respHFlipStep A)
        (foQromIdealGame (mlkemFOScheme mlkem512 Bool) respHFlipStep A) : ℝ) ≤
        4 * (1 : ℝ) / Real.sqrt ((2 : ℝ) ^ mlkem512.n) +
          8 * (1 : ℝ) * Real.sqrt (coreNoiseFailureProbability mlkem512 727) +
          2 * Real.sqrt
            ((1 : ℝ) * foQromFindProb (mlkemFOScheme mlkem512 Bool) respHFlipStep A) := by
  classical
  intro A
  have hguards : 727 + scalarCompressionAllowance mlkem512 ≤ 831 ∧ 4 * 831 + 2 < mlkem512.q := by
    decide
  refine ⟨respHFlipStep_true_ne_refl, ?_⟩
  simpa only [A, Nat.cast_one] using
    mlkem_foQrom_advantage_le_semiclassical mlkem512 hguards.1 hguards.2 respHFlipStep A

/-- Negative witness (transform divergence from FIPS 203 `FO-notbot_m` / `MLKEMTransform`): in
`mlkemFOScheme toyParams Bool`, the `hashH` oracle depends on the ciphertext `c` (returning
distinct keys for the same `m` on `c₁ ≠ c₂`, unlike `c`-independent `(G (m, H(ek))).1`), and
rejected decapsulation queries `c₁ ≠ cStar` answer with the same `H(dk.fallback, c₁)` table. -/
private example :
    let c₁ : Ciphertext toyParams := (fun _ _ => 0, fun _ => 0)
    let c₂ : Ciphertext toyParams := (fun _ _ => 0, fun _ => 1)
    let cStar : Ciphertext toyParams := (fun _ _ => 1, fun _ => 0)
    let m : Fin toyParams.n → Bool := fun _ => false
    let dk : ImplicitSK (PublicKey toyParams) (SecretKey toyParams) (Fin toyParams.n → Bool) :=
      { pk := (0, 0), sk := 0, fallback := fun _ => true }
    let G : (Fin toyParams.n → Bool) → Coins toyParams := fun _ => (0, 0, fun _ => 1)
    let H : (Fin toyParams.n → Bool) × Ciphertext toyParams → Bool := fun p => decide (p.2 = c₁)
    c₁ ≠ c₂ ∧
      foRealOracle (mlkemFOScheme toyParams Bool) dk cStar G H (.hashH m c₁) ≠
        foRealOracle (mlkemFOScheme toyParams Bool) dk cStar G H (.hashH m c₂) ∧
      foRealOracle (mlkemFOScheme toyParams Bool) dk cStar G H (.decaps c₁) =
        .respDecaps (some (H (dk.fallback, c₁))) := by
  intro c₁ c₂ cStar m dk G H
  have hne : c₁ ≠ c₂ := by
    intro h
    have hv : (0 : Fin (2 ^ toyParams.dv)) = 1 := congrFun (congrArg Prod.snd h) 0
    exact absurd hv (by decide)
  have hstar : c₁ ≠ cStar := by
    intro h
    have hu : (0 : Fin (2 ^ toyParams.du)) = 1 := congrFun (congrFun (congrArg Prod.fst h) 0) 0
    exact absurd hu (by decide)
  have hreenc : encrypt toyParams dk.pk
      (decrypt toyParams dk.sk c₁) (G (decrypt toyParams dk.sk c₁)) ≠ c₁ := by
    intro h
    have hv := congrFun (congrArg Prod.snd h) 0
    exact absurd hv (by decide)
  refine ⟨hne, ?_, ?_⟩
  · simp [foRealOracle, H, hne.symm]
  · simp only [foRealOracle, hstar, ↓reduceIte, Scheme.decapsNotBot, Scheme.decapsNotBotM_eq,
      mlkemFOScheme, toExplicitCoinPKE]
    congr 2
    change (if encrypt toyParams dk.pk (decrypt toyParams dk.sk c₁)
        (G (decrypt toyParams dk.sk c₁)) = c₁
      then H (decrypt toyParams dk.sk c₁, c₁) else H (dk.fallback, c₁)) = H (dk.fallback, c₁)
    simp only [hreenc, ↓reduceIte]

/-- Negative witness (non-uniform CBD-valued QROM oracle `G`): `(mlkemFOScheme toyParams
Bool).coinTable` assigns probability `0` to any oracle outputting a coin vector with coefficient
`2 : ZMod 17` (outside the `η₁ = 1` centered-binomial support `{-1, 0, 1}`), so `coinTable` is not
uniform over `(Fin toyParams.n → Bool) → Coins toyParams`. -/
private example :
    let badCoins : Coins toyParams := (fun _ _ => (2 : ZMod 17), 0, 0)
    (mlkemFOScheme toyParams Bool).coinTable (fun _ => badCoins) = 0 ∧
      (mlkemFOScheme toyParams Bool).coinTable ≠
        PMF.uniformOfFintype ((Fin toyParams.n → Bool) → Coins toyParams) := by
  intro badCoins
  have hnotmem : badCoins ∉ (ProbComp.eval (sampleCoins toyParams)).support := by
    intro h
    simp only [sampleCoins, sampleVecCBD, samplePolyCBD, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_replicateFin, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at h
    rcases h with ⟨r, hr, _, _, _, _, hEq⟩
    have hrEq : r = fun _ _ => (2 : ZMod 17) := (Prod.mk.inj hEq).1.symm
    have h0 := (PMF.mem_support_pi_iff _ _).mp hr 0
    simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h0
    rcases h0 with ⟨coeffs, hcoeffs, hfun⟩
    simp only [OracleComp.replicateFin_succ, OracleComp.replicateFin_zero, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.support_bind, PMF.support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hcoeffs
    rcases hcoeffs with ⟨z, hz, hcons⟩
    have hbd := (ProbComp.mem_support_sampleCenteredBinomial_iff 1 z).mp hz
    have hval : (z : ZMod 17) = 2 := by
      have h0' : z = coeffs (0 : Fin 1) := congrFun hcons.symm (0 : Fin 1)
      have h1 := congrFun (congrFun hrEq (0 : Fin 1)) (0 : Fin 1)
      have h2 := congrFun hfun (0 : Fin 1)
      exact (congrArg (Int.cast : ℤ → ZMod 17) h0').trans (h2.symm.trans h1)
    have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hcases with hc | hc | hc <;> rw [hc] at hval <;> exact absurd hval (by decide)
  have hzero : (mlkemFOScheme toyParams Bool).coinTable (fun _ => badCoins) = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro h
    exact hnotmem ((PMF.mem_support_pi_iff _ _).mp h (fun _ => false))
  refine ⟨hzero, fun heq => ?_⟩
  have hpos : (PMF.uniformOfFintype ((Fin toyParams.n → Bool) → Coins toyParams))
      (fun _ => badCoins) ≠ 0 := by
    rw [← PMF.mem_support_iff]
    exact PMF.mem_support_uniformOfFintype _
  exact hpos (heq ▸ hzero)

open Classical in
private theorem fixedOracleGame_respHFlipStep_eq
    (ch : KEM.Challenge (PublicKey singletonParams) (Ciphertext singletonParams) Bool)
    (O : FOQromQuery (Fin 0 → Bool) (Ciphertext singletonParams) →
      FOQromResp (Coins singletonParams) Bool) (k : Bool)
    (hk : O (FOQromQuery.hashH Fin.elim0 ch.ct) = .respH k) :
    let alg : QuantumOracleAlg (FOQromQuery (Fin 0 → Bool) (Ciphertext singletonParams))
        (ZMod 2) Unit :=
      { queries := 1
        init := ket (FOQromQuery.hashH Fin.elim0 ch.ct, (0 : ZMod 2), ())
        unitary := fun _ => LinearIsometry.id }
    (fixedOracleGame respHFlipStep alg (norm_ket _).le O
      {(FOQromQuery.hashH Fin.elim0 ch.ct, if ch.key then 1 else 0, ())} true).toReal =
      if k = ch.key then 1 else 0 := by
  intro alg
  rw [← Game.coe_succProbability, fixedOracleGame, succProbability_stateQromGame,
    Real.coe_toNNReal _ (measureProb_nonneg ..)]
  have hrun : alg.run respHFlipStep O =
      ket (FOQromQuery.hashH Fin.elim0 ch.ct, if k then (1 : ZMod 2) else 0, ()) := by
    ext ⟨q, v, u⟩
    simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, alg,
      LinearIsometry.id_apply, valueOracle_apply, ket_apply]
    by_cases hq : q = FOQromQuery.hashH Fin.elim0 ch.ct
    · subst hq
      rw [hk]
      cases k <;> simp [respHFlipStep, addStep_apply, sub_eq_zero]
    · simp [hq, show (WithLp.toLp 2 fun _ : ZMod 2 => (0 : ℂ)) = 0 from rfl]
  rw [hrun]
  simp only [measureProb, Finset.sum_singleton, ket_apply, Prod.mk.injEq, true_and, and_true]
  cases k <;> cases ch.key <;> simp

/-- Negative witness (singleton-message `n = 0` QROM IND-CCA failure): on `singletonParams` with
non-identity `respHFlipStep` on `V = ZMod 2`, a `1`-query adversary querying `hashH Fin.elim0 c*`
achieves exact `Game.advantage = 1 / 2`. -/
private example :
    open Classical in
    let A : FOQromAdversary (PublicKey singletonParams) (Fin singletonParams.n → Bool)
        (Ciphertext singletonParams) (ZMod 2) Unit Bool :=
      { alg := fun ch =>
          { queries := 1
            init := ket (FOQromQuery.hashH Fin.elim0 ch.ct, (0 : ZMod 2), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun ch =>
          {(FOQromQuery.hashH Fin.elim0 ch.ct, if ch.key then 1 else 0, ())}
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage
      (foQromRealGame (mlkemFOScheme singletonParams Bool) respHFlipStep A)
      (foQromIdealGame (mlkemFOScheme singletonParams Bool) respHFlipStep A) : ℝ) = 1 / 2 := by
  classical
  intro A
  let S := mlkemFOScheme singletonParams Bool
  have hreal : (Game.succProbability (foQromRealGame S respHFlipStep A) : ℝ) = 1 := by
    simp only [foQromRealGame, foQromGame, Scheme.keyGenNotBot, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte,
      Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal]
    have hstepR (ks : PublicKey singletonParams × SecretKey singletonParams) (fb : Fin 0 → Bool)
        (G : (Fin 0 → Bool) → Coins singletonParams) (H : _ → Bool) (mStar : Fin 0 → Bool) :
        let c := encT S.pke G ks.1 mStar
        let ch : KEM.Challenge (PublicKey singletonParams) (Ciphertext singletonParams) Bool :=
          ⟨ks.1, c, H (mStar, c)⟩
        (fixedOracleGame respHFlipStep (A.alg ch) (A.norm_init ch).le
          (foRealOracle S ⟨ks.2, ks.1, fb⟩ c G H) (A.acc ch) true).toReal = 1 := by
      intro c ch
      simpa [ch, A, Subsingleton.elim Fin.elim0 mStar] using
        fixedOracleGame_respHFlipStep_eq ch (foRealOracle S ⟨ks.2, ks.1, fb⟩ c G H)
          (H (Fin.elim0, c)) rfl
    simp only [hstepR, mul_one, Cslib.Probability.PMF.sum_toReal]
  have hideal : (Game.succProbability (foQromIdealGame S respHFlipStep A) : ℝ) = 1 / 2 := by
    simp only [foQromIdealGame, foQromGame, Scheme.keyGenNotBot, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ↓reduceIte,
      Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal]
    have hstepI (ks : PublicKey singletonParams × SecretKey singletonParams) (fb : Fin 0 → Bool)
        (G : (Fin 0 → Bool) → Coins singletonParams) (H : _ → Bool) (mStar : Fin 0 → Bool)
        (kRand : Bool) :
        let c := encT S.pke G ks.1 mStar
        let ch : KEM.Challenge (PublicKey singletonParams) (Ciphertext singletonParams) Bool :=
          ⟨ks.1, c, kRand⟩
        (fixedOracleGame respHFlipStep (A.alg ch) (A.norm_init ch).le
          (foRealOracle S ⟨ks.2, ks.1, fb⟩ c G H) (A.acc ch) true).toReal =
          if H (Fin.elim0, c) = kRand then 1 else 0 :=
      fixedOracleGame_respHFlipStep_eq ⟨ks.1, encT S.pke G ks.1 mStar, kRand⟩
        (foRealOracle S ⟨ks.2, ks.1, fb⟩ (encT S.pke G ks.1 mStar) G H)
        (H (Fin.elim0, encT S.pke G ks.1 mStar)) rfl
    have hhalf (b : Bool) :
        ∑ kRand : Bool, (ProbComp.eval S.sampleKey kRand).toReal *
          (if b = kRand then (1 : ℝ) else 0) = 1 / 2 := by
      simp only [S, mlkemFOScheme, ProbComp.eval_uniform,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      norm_num
    simp only [hstepI, hhalf, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_advantage, hreal, hideal]
  norm_num

end Cslib.Crypto.MLKEM
