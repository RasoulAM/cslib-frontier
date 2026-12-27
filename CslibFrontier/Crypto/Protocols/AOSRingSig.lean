/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# CDS-Style and Homogeneous Schnorr AOS Ring Signatures: algebraic and exact-PMF core

This module formalizes the algebraic completeness and exact unconditional `PMF` signer-ambiguity
core of Schnorr-type ring signatures over a homogeneous additive `ZMod q`-module `G` with
non-identity generator `g : G` and non-empty ring of pairwise distinct non-identity subgroup public
keys `ring : Fin n → G` (`ValidRing q g ring`):
1. **CDS-style additive-challenge ring signatures:** Fiat-Shamir 1-out-of-`n` Schnorr OR-proofs
   motivated by `[CramerDamgardSchoenmakers1994]`, using `RingSig G q n` (`commit`, `chal`,
   `resp`) with ring-validity guard `ValidRing q g ring` and verifier equation
   `∑ i, sig.chal i = H ring m sig.commit`.
2. **Homogeneous Schnorr AOS cyclic-chain ring signatures:** specializing the cyclic-chain
   construction of Abe, Ohkubo, and Suzuki (ASIACRYPT 2002) to a single `ZMod q`-module `G`, using
   `CyclicSig q n` (`c0`, `resp`) with ring-validity guard `ValidRing q g ring` and position-indexed
   cyclic transitions `H ring m i (s_i • g - c_i • ring i)`.

## Scope

This module models fixed-group algebraic completeness, subgroup ring validation, and unconditional
finite-`PMF` signer ambiguity; no section, theorem, or page numbers of
`[CramerDamgardSchoenmakers1994]` or Abe, Ohkubo, and Suzuki (ASIACRYPT 2002) are cited, and this
is not a line-by-line rendering of either paper:
1. **Subgroup ring validation** (`ValidRing`, `validRing_iff`): requires `0 < n`, `g ≠ 0`,
   `Function.Injective ring`, and `∀ i : Fin n, ring i ≠ 0 ∧ ∃ x : ZMod q, x ≠ 0 ∧ ring i = x • g`.
   Enforced across `verify`, `aosVerify`, `sign`, `aosSign`, `signDist`, and `aosSignDist` so empty
   rings, zero generators, identity ring members, duplicate keys, and non-subgroup decoy keys are
   rejected and every CDS commitment `sig.commit i` in `signDist` support lies in `⟨g⟩`.
2. **CDS-style ring signing and verification** (`RingSig`, `verify`, `sign`, `signDist`): validated
   `Option`-returning signing and `PMF (Option (RingSig G q n))` coin distribution with exact
   completeness (`verify_sign`, `verify_of_sign_eq_some`), support soundness and subgroup-commitment
   invariance (`verify_of_mem_support_signDist`), and unconditional zero-ROM `PMF` signer ambiguity
   (`signDist_eq`) whenever `ring π₁ = sk₁ • g` and `ring π₂ = sk₂ • g`.
3. **Homogeneous Schnorr AOS cyclic-chain signing and verification** (`CyclicSig`, `aosStep`,
   `aosWalk`, `aosVerify`, `aosSign`, `aosSignDist`): domain-separates each step hash by the ring
   index `i : Fin n` (`H ring m i (s • g - c • ring i)`), with exact completeness
   (`aosVerify_aosSign`, `aosVerify_of_aosSign_eq_some`), support soundness
   (`aosVerify_of_mem_support_aosSignDist`), and unconditional zero-ROM `PMF` signer ambiguity
   (`aosSignDist_eq`) whenever `ring π₁ = sk₁ • g` and `ring π₂ = sk₂ • g`.

Computational unforgeability (forking lemma, random-oracle extraction, discrete-log hardness),
heterogeneous-key AOS rings combining discrete logarithms and trapdoor one-way functions,
linkability, and PPT encodings are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.AOSRingSig.ValidRing`: non-empty, non-identity generator, pairwise
  distinct non-identity subgroup public-key ring predicate.
* `Cslib.Crypto.Protocols.AOSRingSig.RingSig`: CDS-style Schnorr ring signature structure
  `(commit, chal, resp)`.
* `Cslib.Crypto.Protocols.AOSRingSig.verify`,
  `Cslib.Crypto.Protocols.AOSRingSig.sign`,
  `Cslib.Crypto.Protocols.AOSRingSig.signDist`: validated CDS-style verification, `Option` signing,
  and uniform coin distribution.
* `Cslib.Crypto.Protocols.AOSRingSig.signCommit`,
  `Cslib.Crypto.Protocols.AOSRingSig.signChalPi`: commitment and closing-challenge helpers exposed
  so `sign` reduces transparently under `decide`.
* `Cslib.Crypto.Protocols.AOSRingSig.CyclicSig`: compact AOS cyclic-chain ring signature
  `(c0, resp)`.
* `Cslib.Crypto.Protocols.AOSRingSig.aosStep`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosWalk`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosVerify`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosSign`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosSignDist`: position-indexed AOS cyclic-chain verification,
  validated `Option` signing, and uniform coin distribution.
* `Cslib.Crypto.Protocols.AOSRingSig.aosResp`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosSeedC0`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosChalPi`: response-table and walk helpers exposed so
  `aosSign` reduces transparently under `decide`.

## Main results

* `Cslib.Crypto.Protocols.AOSRingSig.validRing_iff`: minimal characterization of `ValidRing`
  deriving `g ≠ 0` and nonzero discrete-log scalars automatically.
* `Cslib.Crypto.Protocols.AOSRingSig.sign_eq_none_iff`,
  `Cslib.Crypto.Protocols.AOSRingSig.verify_of_sign_eq_some`,
  `Cslib.Crypto.Protocols.AOSRingSig.verify_sign`: exact rejection characterization, unconditional
  output soundness, and completeness of validated CDS-style ring signing.
* `Cslib.Crypto.Protocols.AOSRingSig.signDist_eq_pure_none_iff`,
  `Cslib.Crypto.Protocols.AOSRingSig.verify_of_mem_support_signDist`,
  `Cslib.Crypto.Protocols.AOSRingSig.signDist_eq`: abort characterization, support soundness and
  `⟨g⟩`-commitment invariance, and unconditional zero-ROM `PMF` signer ambiguity for CDS-style ring
  signatures.
* `Cslib.Crypto.Protocols.AOSRingSig.aosSign_eq_none_iff`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosVerify_of_aosSign_eq_some`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosVerify_aosSign`: exact rejection characterization,
  unconditional output soundness, and completeness of validated homogeneous Schnorr AOS cyclic-chain
  ring signing.
* `Cslib.Crypto.Protocols.AOSRingSig.aosSignDist_eq_pure_none_iff`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosVerify_of_mem_support_aosSignDist`,
  `Cslib.Crypto.Protocols.AOSRingSig.aosSignDist_eq`: abort characterization, support soundness, and
  unconditional zero-ROM `PMF` signer ambiguity for homogeneous Schnorr AOS cyclic-chain ring
  signatures.

## References

* [R. Cramer, I. Damgård, B. Schoenmakers, *Proofs of Partial Knowledge and Simplified Design of
  Witness Hiding Protocols*][CramerDamgardSchoenmakers1994], CRYPTO 1994 (interactive 3-move OR
  proofs motivating the additive-challenge construction).
* M. Abe, M. Ohkubo, K. Suzuki, *1-out-of-n Signatures from a Variety of Keys*, ASIACRYPT 2002
  (general heterogeneous-key cyclic ring signature construction).
-/

public section

namespace Cslib.Crypto.Protocols.AOSRingSig

open Cslib.Probability

/-- Non-degenerate subgroup ring predicate over `ZMod q`: the ring is non-empty (`0 < n`), the
generator is non-identity (`g ≠ 0`), public keys are pairwise distinct (`Function.Injective ring`),
and every member key is a non-identity element of `⟨g⟩` (`ring i ≠ 0` and `ring i = x • g` for some
`x ≠ 0` in `ZMod q`). -/
@[expose] def ValidRing (q : ℕ) {n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (ring : Fin n → G) : Prop :=
  0 < n ∧ g ≠ 0 ∧ Function.Injective ring ∧
    ∀ i : Fin n, ring i ≠ 0 ∧ ∃ x : ZMod q, x ≠ 0 ∧ ring i = x • g

/-- Handwritten `Decidable` instance for `ValidRing` over nonzero `q`. -/
instance instDecidableValidRing {q n : ℕ} [NeZero q] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {g : G} {ring : Fin n → G} :
    Decidable (ValidRing q g ring) :=
  if h : 0 < n ∧ g ≠ 0 ∧ (∀ i j : Fin n, ring i = ring j → i = j) ∧
      ∀ i : Fin n, ring i ≠ 0 ∧ ∃ x : ZMod q, x ≠ 0 ∧ ring i = x • g then
    isTrue (let ⟨hn, hg, hinj, hsub⟩ := h; ⟨hn, hg, fun _ _ hij => hinj _ _ hij, hsub⟩)
  else
    isFalse fun ⟨hn, hg, hinj, hsub⟩ => h ⟨hn, hg, fun _ _ hij => hinj hij, hsub⟩

/-- Equivalent minimal characterization of `ValidRing`: `0 < n`, `Function.Injective ring`, and
every member key `ring i` is nonzero and of the form `x • g` (from which `g ≠ 0` and `x ≠ 0`
follow automatically). -/
theorem validRing_iff (q : ℕ) {n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (ring : Fin n → G) :
    ValidRing q g ring ↔
      0 < n ∧ Function.Injective ring ∧
        ∀ i : Fin n, ring i ≠ 0 ∧ ∃ x : ZMod q, ring i = x • g := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases h with ⟨hn, _, hinj, hsub⟩
    refine ⟨hn, hinj, fun i => ?_⟩
    rcases hsub i with ⟨hi0, x, _, hx⟩
    exact ⟨hi0, x, hx⟩
  · rintro ⟨hn, hinj, hsub⟩
    have hg : g ≠ 0 := by
      rcases hsub ⟨0, hn⟩ with ⟨h0, x, hx⟩
      intro hg0
      exact h0 (by rw [hx, hg0, smul_zero])
    refine ⟨hn, hg, hinj, fun i => ?_⟩
    rcases hsub i with ⟨hi0, x, hx⟩
    refine ⟨hi0, x, ?_, hx⟩
    intro hx0
    exact hi0 (by rw [hx, hx0, zero_smul])

/-- CDS-style Schnorr ring signature over `n` public keys with commitments `commit`, per-member
challenges `chal`, and responses `resp`. -/
@[ext]
structure RingSig (G : Type*) (q n : ℕ) where
  /-- Per-member Schnorr commitments `R_i`. -/
  commit : Fin n → G
  /-- Per-member challenges `c_i` summing to `H ring m commit`. -/
  chal : Fin n → ZMod q
  /-- Per-member responses `s_i`. -/
  resp : Fin n → ZMod q

/-- Handwritten `DecidableEq` for `RingSig` so downstream `decide` proofs evaluate transparently. -/
instance instDecidableEqRingSig {G : Type*} {q n : ℕ} [DecidableEq G] :
    DecidableEq (RingSig G q n)
  | ⟨r₁, c₁, s₁⟩, ⟨r₂, c₂, s₂⟩ =>
    if hr : r₁ = r₂ then
      if hc : c₁ = c₂ then
        if hs : s₁ = s₂ then isTrue (by cases hr; cases hc; cases hs; rfl)
        else isFalse (fun h => hs (congrArg RingSig.resp h))
      else isFalse (fun h => hc (congrArg RingSig.chal h))
    else isFalse (fun h => hr (congrArg RingSig.commit h))

/-- Compact AOS cyclic-chain Schnorr ring signature storing a single seed challenge `c0` and `n`
scalar responses `resp`. -/
@[ext]
structure CyclicSig (q n : ℕ) where
  /-- Seed challenge entering index `0` of the cyclic ring. -/
  c0 : ZMod q
  /-- Per-member responses `s_i`. -/
  resp : Fin n → ZMod q

/-- Handwritten `DecidableEq` for `CyclicSig` so downstream `decide` proofs evaluate
transparently. -/
instance instDecidableEqCyclicSig {q n : ℕ} : DecidableEq (CyclicSig q n)
  | ⟨c₁, s₁⟩, ⟨c₂, s₂⟩ =>
    if hc : c₁ = c₂ then
      if hs : s₁ = s₂ then isTrue (by cases hc; cases hs; rfl)
      else isFalse (fun h => hs (congrArg CyclicSig.resp h))
    else isFalse (fun h => hc (congrArg CyclicSig.c0 h))

section CDS

variable {q n : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Validated CDS-style `n`-member Schnorr ring verification predicate: `ValidRing q g ring` holds,
every index `i` satisfies `s_i • g = R_i + c_i • ring i`, and the challenges sum to
`H ring m R`. -/
@[expose] def verify (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (sig : RingSig G q n) : Prop :=
  ValidRing q g ring ∧
    (∀ i : Fin n, sig.resp i • g = sig.commit i + sig.chal i • ring i) ∧
    ∑ i : Fin n, sig.chal i = H ring m sig.commit

/-- Handwritten `Decidable` instance for `verify` over nonzero `q`. -/
instance instDecidableVerify [NeZero q] [DecidableEq G] {g : G}
    {H : (Fin n → G) → M → (Fin n → G) → ZMod q} {ring : Fin n → G} {m : M}
    {sig : RingSig G q n} :
    Decidable (verify g H ring m sig) :=
  inferInstanceAs (Decidable (ValidRing q g ring ∧
    (∀ i : Fin n, sig.resp i • g = sig.commit i + sig.chal i • ring i) ∧
    ∑ i : Fin n, sig.chal i = H ring m sig.commit))

/-- CDS-style commitment vector for signer `π` with nonce `r` and simulated transcripts. -/
@[expose] def signCommit (g : G) (ring : Fin n → G) (π : Fin n) (r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) : Fin n → G :=
  fun i => if hi : i = π then r • g else sSim ⟨i, hi⟩ • g - cSim ⟨i, hi⟩ • ring i

/-- CDS-style challenge at the signer's index `π`, closing the sum to `H ring m commit`. -/
@[expose] def signChalPi (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) (r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) : ZMod q :=
  H ring m (signCommit g ring π r cSim sSim) - ∑ j : {j : Fin n // j ≠ π}, cSim j

private def rawSign (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) (sk r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) : RingSig G q n where
  commit := signCommit g ring π r cSim sSim
  chal i := if hi : i = π then signChalPi g H ring m π r cSim sSim else cSim ⟨i, hi⟩
  resp i := if hi : i = π then r + signChalPi g H ring m π r cSim sSim * sk else sSim ⟨i, hi⟩

private theorem rawSign_equations (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) {sk : ZMod q} (hsk : ring π = sk • g)
    (r : ZMod q) (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) :
    (∀ i : Fin n, (rawSign g H ring m π sk r cSim sSim).resp i • g =
        (rawSign g H ring m π sk r cSim sSim).commit i +
          (rawSign g H ring m π sk r cSim sSim).chal i • ring i) ∧
      ∑ i : Fin n, (rawSign g H ring m π sk r cSim sSim).chal i =
        H ring m (rawSign g H ring m π sk r cSim sSim).commit := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [rawSign, signCommit]
    by_cases hi : i = π
    · subst hi
      simp only [↓reduceDIte, hsk, add_smul, mul_smul]
    · simp only [hi, ↓reduceDIte, sub_add_cancel]
  · dsimp only [rawSign]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ π]
    have hrest :
        (∑ j : {j : Fin n // j ≠ π},
            if hi : (j : Fin n) = π then signChalPi g H ring m π r cSim sSim else cSim ⟨j, hi⟩) =
          ∑ j : {j : Fin n // j ≠ π}, cSim j :=
      Finset.sum_congr rfl fun j _ => by simp only [j.property, ↓reduceDIte]
    rw [hrest]
    simp only [↓reduceDIte, signChalPi, sub_add_cancel]

/-- Validated CDS-style ring signing for signer index `π : Fin n` with secret key `sk`, fresh nonce
`r`, and simulated challenge/response pairs `(cSim, sSim)` on `{i : Fin n // i ≠ π}`, returning
`none` unless `ValidRing q g ring` and `ring π = sk • g`. -/
@[expose] def sign [NeZero q] [DecidableEq G] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) (sk r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) : Option (RingSig G q n) :=
  if ValidRing q g ring ∧ ring π = sk • g then
    some
      { commit := signCommit g ring π r cSim sSim
        chal := fun i => if hi : i = π then signChalPi g H ring m π r cSim sSim else cSim ⟨i, hi⟩
        resp := fun i =>
          if hi : i = π then r + signChalPi g H ring m π r cSim sSim * sk else sSim ⟨i, hi⟩ }
  else
    none

/-- `sign` aborts with `none` if and only if either `ValidRing q g ring` or `ring π = sk • g`
fails. -/
theorem sign_eq_none_iff [NeZero q] [DecidableEq G] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) (sk r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) :
    sign g H ring m π sk r cSim sSim = none ↔ ¬ (ValidRing q g ring ∧ ring π = sk • g) := by
  simp only [sign, ite_eq_right_iff, reduceCtorEq]

/-- Every signature returned by `sign` satisfies `verify`. -/
theorem verify_of_sign_eq_some [NeZero q] [DecidableEq G] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) (sk r : ZMod q)
    (cSim sSim : {i : Fin n // i ≠ π} → ZMod q)
    {sig : RingSig G q n} (hsig : sign g H ring m π sk r cSim sSim = some sig) :
    verify g H ring m sig := by
  by_cases hv : ValidRing q g ring ∧ ring π = sk • g
  · simp only [sign, hv, and_self, ↓reduceIte, Option.some.injEq] at hsig
    change rawSign g H ring m π sk r cSim sSim = sig at hsig
    subst hsig
    rcases hv with ⟨hring, hsk⟩
    exact ⟨hring, rawSign_equations g H ring m π hsk r cSim sSim⟩
  · simp only [sign, hv, ↓reduceIte, reduceCtorEq] at hsig

/-- **CDS completeness**: whenever `ValidRing q g ring` and `ring π = sk • g`, `sign` returns
`some sig` satisfying `verify` for every `H`, `r`, `cSim`, and `sSim`. -/
theorem verify_sign [NeZero q] [DecidableEq G] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) {sk : ZMod q}
    (hring : ValidRing q g ring) (hsk : ring π = sk • g)
    (r : ZMod q) (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) :
    ∃ sig, sign g H ring m π sk r cSim sSim = some sig ∧ verify g H ring m sig := by
  have hsig : sign g H ring m π sk r cSim sSim =
      some (rawSign g H ring m π sk r cSim sSim) := by
    simp only [sign, rawSign, hring, hsk, and_self, ↓reduceIte]
  exact ⟨_, hsig, verify_of_sign_eq_some g H ring m π sk r cSim sSim hsig⟩

end CDS

section CDSProbability

variable {q n : ℕ} {G : Type} {M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Validated probabilistic CDS-style signing distribution: under `ValidRing q g ring` and
`ring π = sk • g`, draws `r`, `cSim`, and `sSim` uniformly from `ZMod q` and emits `some` valid
`RingSig`; otherwise returns `PMF.pure none`. -/
@[expose] noncomputable def signDist [NeZero q] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q) (ring : Fin n → G) (m : M)
    (π : Fin n) (sk : ZMod q) : PMF (Option (RingSig G q n)) :=
  open scoped Classical in
  if ValidRing q g ring ∧ ring π = sk • g then do
    let r ← PMF.uniformOfFintype (ZMod q)
    let cSim ← PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)
    let sSim ← PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)
    return some
      { commit := signCommit g ring π r cSim sSim
        chal := fun i => if hi : i = π then signChalPi g H ring m π r cSim sSim else cSim ⟨i, hi⟩
        resp := fun i =>
          if hi : i = π then r + signChalPi g H ring m π r cSim sSim * sk else sSim ⟨i, hi⟩ }
  else
    PMF.pure none

/-- `signDist` collapses to `PMF.pure none` if and only if either `ValidRing q g ring` or
`ring π = sk • g` fails. -/
theorem signDist_eq_pure_none_iff [NeZero q] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q) (ring : Fin n → G) (m : M)
    (π : Fin n) (sk : ZMod q) :
    signDist g H ring m π sk = PMF.pure none ↔ ¬ (ValidRing q g ring ∧ ring π = sk • g) := by
  classical
  refine ⟨fun heq hv => ?_, fun hnv => by simp only [signDist, hnv, ↓reduceIte]⟩
  have hmem : some (rawSign g H ring m π sk 0 0 0) ∈ (signDist g H ring m π sk).support := by
    simp only [signDist, hv, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, PMF.mem_support_pure_iff,
      true_and]
    exact ⟨0, 0, 0, rfl⟩
  rw [heq, PMF.mem_support_pure_iff] at hmem
  nomatch hmem

/-- Every signature `some sig` in the support of `signDist` satisfies `verify` and places every
per-member commitment `sig.commit i` inside `⟨g⟩`. -/
theorem verify_of_mem_support_signDist [NeZero q] (g : G)
    (H : (Fin n → G) → M → (Fin n → G) → ZMod q) (ring : Fin n → G) (m : M)
    (π : Fin n) (sk : ZMod q) {sig : RingSig G q n}
    (hsig : some sig ∈ (signDist g H ring m π sk).support) :
    verify g H ring m sig ∧ ∀ i : Fin n, ∃ u : ZMod q, sig.commit i = u • g := by
  classical
  supp_cases hsig [signDist] with ⟨⟨hring, hsk⟩, r, cSim, sSim, hsigEq⟩ | ⟨_, hnone⟩
  · simp only [Option.some.injEq] at hsigEq
    change sig = rawSign g H ring m π sk r cSim sSim at hsigEq
    subst hsigEq
    rcases rawSign_equations g H ring m π hsk r cSim sSim with ⟨hresp, hsum⟩
    refine ⟨⟨hring, hresp, hsum⟩, fun i => ?_⟩
    rcases hring with ⟨_, _, _, hsub⟩
    rcases hsub i with ⟨_, x, _, hx⟩
    refine ⟨(rawSign g H ring m π sk r cSim sSim).resp i -
      (rawSign g H ring m π sk r cSim sSim).chal i * x, ?_⟩
    rw [sub_smul, mul_smul, ← hx]
    exact eq_sub_of_add_eq (hresp i).symm
  · nomatch hnone

private theorem rawSign_reparam_roundtrip (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π₁ π₂ : Fin n) {sk₁ sk₂ : ZMod q}
    (hsk₁ : ring π₁ = sk₁ • g) (hsk₂ : ring π₂ = sk₂ • g)
    (r : ZMod q) (cSim sSim : {i : Fin n // i ≠ π₁} → ZMod q) :
    rawSign g H ring m π₂ sk₂
        ((rawSign g H ring m π₁ sk₁ r cSim sSim).resp π₂ -
          (rawSign g H ring m π₁ sk₁ r cSim sSim).chal π₂ * sk₂)
        (fun j => (rawSign g H ring m π₁ sk₁ r cSim sSim).chal j.val)
        (fun j => (rawSign g H ring m π₁ sk₁ r cSim sSim).resp j.val) =
      rawSign g H ring m π₁ sk₁ r cSim sSim := by
  set sig := rawSign g H ring m π₁ sk₁ r cSim sSim
  rcases rawSign_equations g H ring m π₁ hsk₁ r cSim sSim with ⟨hresp, hsum⟩
  have hcom : signCommit g ring π₂ (sig.resp π₂ - sig.chal π₂ * sk₂)
      (fun j => sig.chal j.val) (fun j => sig.resp j.val) = sig.commit := by
    funext i
    simp only [signCommit]
    by_cases hi : i = π₂
    · rw [hi]
      simp only [↓reduceDIte, sub_smul, mul_smul, ← hsk₂]
      exact (eq_sub_of_add_eq (hresp π₂).symm).symm
    · simp only [hi, ↓reduceDIte]
      exact (eq_sub_of_add_eq (hresp i).symm).symm
  have hcPi : signChalPi g H ring m π₂ (sig.resp π₂ - sig.chal π₂ * sk₂)
      (fun j => sig.chal j.val) (fun j => sig.resp j.val) = sig.chal π₂ := by
    rw [signChalPi, hcom, ← hsum, Fintype.sum_eq_add_sum_subtype_ne sig.chal π₂,
      add_sub_cancel_right]
  ext i
  · exact congrFun hcom i
  · simp only [rawSign]
    by_cases hi : i = π₂
    · rw [hi]
      simp only [↓reduceDIte, hcPi]
    · simp only [hi, ↓reduceDIte]
  · simp only [rawSign]
    by_cases hi : i = π₂
    · rw [hi]
      simp only [↓reduceDIte, hcPi, sub_add_cancel]
    · simp only [hi, ↓reduceDIte]

private def reparamMap (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (a b : Fin n) (skA skB : ZMod q) :
    (ZMod q × ({i : Fin n // i ≠ a} → ZMod q) × ({i : Fin n // i ≠ a} → ZMod q)) →
      (ZMod q × ({i : Fin n // i ≠ b} → ZMod q) × ({i : Fin n // i ≠ b} → ZMod q))
  | (r, cSim, sSim) =>
      ( (rawSign g H ring m a skA r cSim sSim).resp b -
          (rawSign g H ring m a skA r cSim sSim).chal b * skB,
        fun j => (rawSign g H ring m a skA r cSim sSim).chal j.val,
        fun j => (rawSign g H ring m a skA r cSim sSim).resp j.val )

private theorem reparamMap_inv (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (a b : Fin n) {skA skB : ZMod q}
    (ha : ring a = skA • g) (hb : ring b = skB • g)
    (x : ZMod q × ({i : Fin n // i ≠ a} → ZMod q) × ({i : Fin n // i ≠ a} → ZMod q)) :
    reparamMap g H ring m b a skB skA (reparamMap g H ring m a b skA skB x) = x := by
  rcases x with ⟨r, cSim, sSim⟩
  simp only [reparamMap]
  rw [rawSign_reparam_roundtrip g H ring m a b ha hb r cSim sSim]
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · simp only [rawSign, ↓reduceDIte, add_sub_cancel_right]
  · simp only [rawSign, j.property, ↓reduceDIte]
  · simp only [rawSign, j.property, ↓reduceDIte]

/-- **Unconditional zero-ROM signer ambiguity (anonymity)**: whenever `ring π₁ = sk₁ • g` and
`ring π₂ = sk₂ • g`, `signDist` produces the exact same `PMF (Option (RingSig G q n))` for every
fixed function `H` and message `m`. -/
theorem signDist_eq [NeZero q] (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q)
    (ring : Fin n → G) (m : M) (π₁ π₂ : Fin n) {sk₁ sk₂ : ZMod q}
    (hsk₁ : ring π₁ = sk₁ • g) (hsk₂ : ring π₂ = sk₂ • g) :
    signDist g H ring m π₁ sk₁ = signDist g H ring m π₂ sk₂ := by
  classical
  by_cases hring : ValidRing q g ring
  · simp only [signDist, hring, hsk₁, hsk₂, and_self, ↓reduceIte,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    relabel_uniform ⟨reparamMap g H ring m π₁ π₂ sk₁ sk₂, reparamMap g H ring m π₂ π₁ sk₂ sk₁,
      reparamMap_inv g H ring m π₁ π₂ hsk₁ hsk₂, reparamMap_inv g H ring m π₂ π₁ hsk₂ hsk₁⟩ with p
    rcases p with ⟨r, cSim, sSim⟩
    exact congrArg (fun s => PMF.pure (some s))
      (rawSign_reparam_roundtrip g H ring m π₁ π₂ hsk₁ hsk₂ r cSim sSim).symm
  · simp only [signDist, hring, false_and, ↓reduceIte]

end CDSProbability

section AOS

variable {q n : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Single position-indexed AOS cyclic-chain transition:
`c_{i+1} = H ring m i (s_i • g - c_i • ring i)`. -/
@[expose] def aosStep (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (i : Fin n) (c s : ZMod q) : ZMod q :=
  H ring m i (s • g - c • ring i)

/-- Fold `aosStep` along an ordered list of ring indices starting from challenge `cInit`. -/
@[expose] def aosWalk (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (resp : Fin n → ZMod q) (cInit : ZMod q)
    (l : List (Fin n)) : ZMod q :=
  l.foldl (fun c i => aosStep g H ring m i c (resp i)) cInit

private theorem aosWalk_append (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (resp : Fin n → ZMod q) (cInit : ZMod q)
    (l₁ l₂ : List (Fin n)) :
    aosWalk g H ring m resp cInit (l₁ ++ l₂) =
      aosWalk g H ring m resp (aosWalk g H ring m resp cInit l₁) l₂ :=
  List.foldl_append

private theorem aosWalk_eq_of_forall_mem (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) {r₁ r₂ : Fin n → ZMod q} {l : List (Fin n)}
    (hagree : ∀ i ∈ l, r₁ i = r₂ i) (cInit : ZMod q) :
    aosWalk g H ring m r₁ cInit l = aosWalk g H ring m r₂ cInit l := by
  induction l generalizing cInit with
  | nil => rfl
  | cons i rest ih =>
    simp only [aosWalk, List.foldl_cons]
    rw [hagree i List.mem_cons_self]
    exact ih (fun j hj => hagree j (List.mem_cons_of_mem i hj)) _

/-- Validated AOS cyclic-chain verification: `ValidRing q g ring` holds and walking position-indexed
`aosStep` around `0, 1, ..., n - 1` starting from `sig.c0` closes back to `sig.c0`. -/
@[expose] def aosVerify (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (sig : CyclicSig q n) : Prop :=
  ValidRing q g ring ∧ aosWalk g H ring m sig.resp sig.c0 (List.finRange n) = sig.c0

/-- Handwritten `Decidable` instance for `aosVerify` over nonzero `q`. -/
instance instDecidableAOSVerify [NeZero q] [DecidableEq G] {g : G}
    {H : (Fin n → G) → M → Fin n → G → ZMod q} {ring : Fin n → G} {m : M}
    {sig : CyclicSig q n} :
    Decidable (aosVerify g H ring m sig) :=
  inferInstanceAs (Decidable (ValidRing q g ring ∧
    aosWalk g H ring m sig.resp sig.c0 (List.finRange n) = sig.c0))

/-- Response table setting index `π` to `sPi` and delegating `i ≠ π` to `sSim`. -/
@[expose] def aosResp (π : Fin n) (sPi : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q)
    (i : Fin n) : ZMod q :=
  if hi : i = π then sPi else sSim ⟨i, hi⟩

/-- Seed challenge `c0` obtained by walking from `π + 1` to `n - 1` starting at
`H ring m π (r • g)`. -/
@[expose] def aosSeedC0 (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) : ZMod q :=
  aosWalk g H ring m (aosResp π 0 sSim) (H ring m π (r • g))
    ((List.finRange n).drop (π.val + 1))

/-- Challenge entering the signer's position `π` obtained by walking from `0` to `π - 1`. -/
@[expose] def aosChalPi (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) : ZMod q :=
  aosWalk g H ring m (aosResp π 0 sSim) (aosSeedC0 g H ring m π r sSim)
    ((List.finRange n).take π.val)

private def rawAosSign (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (sk r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) :
    CyclicSig q n where
  c0 := aosSeedC0 g H ring m π r sSim
  resp := aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim

private theorem finRange_split (π : Fin n) :
    (List.finRange n).take π.val ++ π :: (List.finRange n).drop (π.val + 1) =
      List.finRange n := by
  have hlt : π.val < (List.finRange n).length := by simp
  have hdrop : (List.finRange n).drop π.val = π :: (List.finRange n).drop (π.val + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    simp
  rw [← hdrop, List.take_append_drop]

private theorem mem_split_ne (π : Fin n) :
    (∀ i ∈ (List.finRange n).take π.val, i ≠ π) ∧
      (∀ i ∈ (List.finRange n).drop (π.val + 1), i ≠ π) := by
  have hnodup : ((List.finRange n).take π.val ++
      π :: (List.finRange n).drop (π.val + 1)).Nodup := by
    rw [finRange_split π]
    exact List.nodup_finRange n
  have hmem := (List.nodup_cons.mp (List.nodup_middle.mp hnodup)).left
  refine ⟨fun i hi heq => hmem ?_, fun i hi heq => hmem ?_⟩
  · subst heq; exact List.mem_append_left _ hi
  · subst heq; exact List.mem_append_right _ hi

private theorem aosWalk_rawAosSign (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) {sk : ZMod q} (hsk : ring π = sk • g)
    (r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) :
    aosWalk g H ring m (rawAosSign g H ring m π sk r sSim).resp
      (rawAosSign g H ring m π sk r sSim).c0 (List.finRange n) =
      (rawAosSign g H ring m π sk r sSim).c0 := by
  nth_rw 1 [← finRange_split π]
  rw [aosWalk_append]
  simp only [rawAosSign, aosSeedC0]
  rcases mem_split_ne π with ⟨hneL, hneR⟩
  have hbef : aosWalk g H ring m (aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim)
      (aosWalk g H ring m (aosResp π 0 sSim) (H ring m π (r • g))
        ((List.finRange n).drop (π.val + 1)))
      ((List.finRange n).take π.val) =
      aosWalk g H ring m (aosResp π 0 sSim)
        (aosWalk g H ring m (aosResp π 0 sSim) (H ring m π (r • g))
          ((List.finRange n).drop (π.val + 1)))
        ((List.finRange n).take π.val) :=
    aosWalk_eq_of_forall_mem g H ring m (fun i hi => by
      simp only [aosResp, hneL i hi, ↓reduceDIte]) _
  rw [hbef]
  change aosWalk g H ring m (aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim)
      (aosStep g H ring m π (aosChalPi g H ring m π r sSim)
        (aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim π))
      ((List.finRange n).drop (π.val + 1)) = _
  simp only [aosStep, aosResp, ↓reduceDIte, hsk, add_smul, mul_smul, add_sub_cancel_right]
  exact aosWalk_eq_of_forall_mem g H ring m (fun i hi => by
    simp only [aosResp, hneR i hi, ↓reduceDIte]) _

/-- Validated AOS cyclic-chain signing for signer `π : Fin n` with secret key `sk`, fresh nonce `r`,
and simulated responses `sSim` on `{i : Fin n // i ≠ π}`: verifies `ValidRing q g ring` and
`ring π = sk • g` (returning `none` otherwise), sets `c_{π+1} = H ring m π (r • g)`, walks from
`π + 1` to `n - 1` to recover `c0`, walks from `0` to `π - 1` to compute `c_π`, and sets
`s_π = r + c_π * sk`. -/
@[expose] def aosSign [NeZero q] [DecidableEq G] (g : G)
    (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (sk r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) :
    Option (CyclicSig q n) :=
  if ValidRing q g ring ∧ ring π = sk • g then
    some
      { c0 := aosSeedC0 g H ring m π r sSim
        resp := aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim }
  else
    none

/-- `aosSign` aborts with `none` if and only if either `ValidRing q g ring` or `ring π = sk • g`
fails. -/
theorem aosSign_eq_none_iff [NeZero q] [DecidableEq G] (g : G)
    (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (sk r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) :
    aosSign g H ring m π sk r sSim = none ↔ ¬ (ValidRing q g ring ∧ ring π = sk • g) := by
  simp only [aosSign, ite_eq_right_iff, reduceCtorEq]

/-- Every signature returned by `aosSign` satisfies `aosVerify`. -/
theorem aosVerify_of_aosSign_eq_some [NeZero q] [DecidableEq G] (g : G)
    (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G)
    (m : M) (π : Fin n) (sk r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q)
    {sig : CyclicSig q n} (hsig : aosSign g H ring m π sk r sSim = some sig) :
    aosVerify g H ring m sig := by
  by_cases hv : ValidRing q g ring ∧ ring π = sk • g
  · simp only [aosSign, hv, and_self, ↓reduceIte, Option.some.injEq] at hsig
    change rawAosSign g H ring m π sk r sSim = sig at hsig
    subst hsig
    rcases hv with ⟨hring, hsk⟩
    exact ⟨hring, aosWalk_rawAosSign g H ring m π hsk r sSim⟩
  · simp only [aosSign, hv, ↓reduceIte, reduceCtorEq] at hsig

/-- **AOS completeness**: whenever `ValidRing q g ring` and `ring π = sk • g`, `aosSign` returns
`some sig` closing the cycle and satisfying `aosVerify` for every `π : Fin n`, `H`, `r`, and
`sSim`. -/
theorem aosVerify_aosSign [NeZero q] [DecidableEq G] (g : G)
    (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (π : Fin n) {sk : ZMod q}
    (hring : ValidRing q g ring) (hsk : ring π = sk • g)
    (r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) :
    ∃ sig, aosSign g H ring m π sk r sSim = some sig ∧ aosVerify g H ring m sig := by
  have hsig : aosSign g H ring m π sk r sSim = some (rawAosSign g H ring m π sk r sSim) := by
    simp only [aosSign, rawAosSign, hring, hsk, and_self, ↓reduceIte]
  exact ⟨_, hsig, aosVerify_of_aosSign_eq_some g H ring m π sk r sSim hsig⟩

end AOS

section AOSProbability

variable {q n : ℕ} {G : Type} {M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Challenge entering index `i : Fin n` during AOS cyclic verification. -/
private def aosChalAt (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G)
    (m : M) (resp : Fin n → ZMod q) (c0 : ZMod q) (i : Fin n) : ZMod q :=
  aosWalk g H ring m resp c0 ((List.finRange n).take i.val)

/-- Validated probabilistic AOS cyclic-chain signing distribution: under `ValidRing q g ring` and
`ring π = sk • g`, draws `r` and `sSim` uniformly and emits `some` valid `CyclicSig`; otherwise
returns `PMF.pure none`. -/
@[expose] noncomputable def aosSignDist [NeZero q] (g : G)
    (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G) (m : M) (π : Fin n)
    (sk : ZMod q) : PMF (Option (CyclicSig q n)) :=
  open scoped Classical in
  if ValidRing q g ring ∧ ring π = sk • g then do
    let r ← PMF.uniformOfFintype (ZMod q)
    let sSim ← PMF.uniformOfFintype ({i : Fin n // i ≠ π} → ZMod q)
    return some
      { c0 := aosSeedC0 g H ring m π r sSim
        resp := aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim }
  else
    PMF.pure none

/-- `aosSignDist` collapses to `PMF.pure none` if and only if either `ValidRing q g ring` or
`ring π = sk • g` fails. -/
theorem aosSignDist_eq_pure_none_iff [NeZero q] (g : G)
    (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G) (m : M) (π : Fin n)
    (sk : ZMod q) :
    aosSignDist g H ring m π sk = PMF.pure none ↔ ¬ (ValidRing q g ring ∧ ring π = sk • g) := by
  classical
  refine ⟨fun heq hv => ?_, fun hnv => by simp only [aosSignDist, hnv, ↓reduceIte]⟩
  have hmem : some (rawAosSign g H ring m π sk 0 0) ∈ (aosSignDist g H ring m π sk).support := by
    simp only [aosSignDist, hv, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, PMF.mem_support_pure_iff,
      true_and]
    exact ⟨0, 0, rfl⟩
  rw [heq, PMF.mem_support_pure_iff] at hmem
  nomatch hmem

/-- Every signature `some sig` in the support of `aosSignDist` satisfies `aosVerify`. -/
theorem aosVerify_of_mem_support_aosSignDist [NeZero q] (g : G)
    (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G) (m : M) (π : Fin n)
    (sk : ZMod q) {sig : CyclicSig q n}
    (hsig : some sig ∈ (aosSignDist g H ring m π sk).support) :
    aosVerify g H ring m sig := by
  classical
  supp_cases hsig [aosSignDist] with ⟨⟨hring, hsk⟩, r, sSim, hsigEq⟩ | ⟨_, hnone⟩
  · simp only [Option.some.injEq] at hsigEq
    change sig = rawAosSign g H ring m π sk r sSim at hsigEq
    subst hsigEq
    exact ⟨hring, aosWalk_rawAosSign g H ring m π hsk r sSim⟩
  · nomatch hnone

private theorem rawAosSign_reparam_roundtrip (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (π₁ π₂ : Fin n) {sk₁ sk₂ : ZMod q}
    (hsk₁ : ring π₁ = sk₁ • g) (hsk₂ : ring π₂ = sk₂ • g)
    (r : ZMod q) (sSim : {i : Fin n // i ≠ π₁} → ZMod q) :
    rawAosSign g H ring m π₂ sk₂
        ((rawAosSign g H ring m π₁ sk₁ r sSim).resp π₂ -
          aosChalAt g H ring m (rawAosSign g H ring m π₁ sk₁ r sSim).resp
            (rawAosSign g H ring m π₁ sk₁ r sSim).c0 π₂ * sk₂)
        (fun j => (rawAosSign g H ring m π₁ sk₁ r sSim).resp j.val) =
      rawAosSign g H ring m π₁ sk₁ r sSim := by
  set sig := rawAosSign g H ring m π₁ sk₁ r sSim
  set cPi2 := aosChalAt g H ring m sig.resp sig.c0 π₂
  have hfull := aosWalk_rawAosSign g H ring m π₁ hsk₁ r sSim
  rcases mem_split_ne π₂ with ⟨hneL, hneR⟩
  have hc0 : aosSeedC0 g H ring m π₂ (sig.resp π₂ - cPi2 * sk₂)
      (fun j => sig.resp j.val) = sig.c0 := by
    simp only [aosSeedC0]
    have hstep : H ring m π₂ ((sig.resp π₂ - cPi2 * sk₂) • g) =
        aosStep g H ring m π₂ cPi2 (sig.resp π₂) := by
      simp only [aosStep, sub_smul, mul_smul, ← hsk₂]
    rw [hstep, aosWalk_eq_of_forall_mem g H ring m (r₂ := sig.resp) (fun i hi => by
      simp only [aosResp, hneR i hi, ↓reduceDIte]) _]
    rw [← finRange_split π₂, aosWalk_append] at hfull
    exact hfull
  have hcPi2 : aosChalPi g H ring m π₂ (sig.resp π₂ - cPi2 * sk₂)
      (fun j => sig.resp j.val) = cPi2 := by
    simp only [aosChalPi, hc0]
    rw [aosWalk_eq_of_forall_mem g H ring m (r₂ := sig.resp) (fun i hi => by
      simp only [aosResp, hneL i hi, ↓reduceDIte]) _]
    rfl
  ext i
  · exact hc0
  · simp only [rawAosSign, hcPi2]
    by_cases hi : i = π₂
    · rw [hi]
      simp only [aosResp, ↓reduceDIte, sub_add_cancel]
    · simp only [aosResp, hi, ↓reduceDIte]

private def aosReparamMap (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (a b : Fin n) (skA skB : ZMod q) :
    (ZMod q × ({i : Fin n // i ≠ a} → ZMod q)) →
      (ZMod q × ({i : Fin n // i ≠ b} → ZMod q))
  | (r, sSim) =>
      ( (rawAosSign g H ring m a skA r sSim).resp b -
          aosChalAt g H ring m (rawAosSign g H ring m a skA r sSim).resp
            (rawAosSign g H ring m a skA r sSim).c0 b * skB,
        fun j => (rawAosSign g H ring m a skA r sSim).resp j.val )

private theorem aosReparamMap_inv (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (a b : Fin n) {skA skB : ZMod q}
    (ha : ring a = skA • g) (hb : ring b = skB • g)
    (x : ZMod q × ({i : Fin n // i ≠ a} → ZMod q)) :
    aosReparamMap g H ring m b a skB skA (aosReparamMap g H ring m a b skA skB x) = x := by
  rcases x with ⟨r, sSim⟩
  simp only [aosReparamMap]
  rw [rawAosSign_reparam_roundtrip g H ring m a b ha hb r sSim]
  rcases mem_split_ne a with ⟨hneL, _⟩
  have hcPi : aosChalAt g H ring m (rawAosSign g H ring m a skA r sSim).resp
      (rawAosSign g H ring m a skA r sSim).c0 a =
      aosChalPi g H ring m a r sSim := by
    simp only [aosChalAt, aosChalPi, rawAosSign, aosSeedC0]
    exact aosWalk_eq_of_forall_mem g H ring m (fun i hi => by
      simp only [aosResp, hneL i hi, ↓reduceDIte]) _
  refine Prod.ext ?_ (funext fun j => ?_)
  · rw [hcPi]
    simp only [rawAosSign, aosResp, ↓reduceDIte, add_sub_cancel_right]
  · simp only [rawAosSign, aosResp, j.property, ↓reduceDIte]

/-- **AOS unconditional zero-ROM signer ambiguity (anonymity)**: whenever `ring π₁ = sk₁ • g` and
`ring π₂ = sk₂ • g`, `aosSignDist` produces the exact same `PMF (Option (CyclicSig q n))` for every
fixed position-indexed chain hash `H` and message `m`. -/
theorem aosSignDist_eq [NeZero q] (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q)
    (ring : Fin n → G) (m : M) (π₁ π₂ : Fin n) {sk₁ sk₂ : ZMod q}
    (hsk₁ : ring π₁ = sk₁ • g) (hsk₂ : ring π₂ = sk₂ • g) :
    aosSignDist g H ring m π₁ sk₁ = aosSignDist g H ring m π₂ sk₂ := by
  classical
  by_cases hring : ValidRing q g ring
  · simp only [aosSignDist, hring, hsk₁, hsk₂, and_self, ↓reduceIte,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    relabel_uniform ⟨aosReparamMap g H ring m π₁ π₂ sk₁ sk₂,
      aosReparamMap g H ring m π₂ π₁ sk₂ sk₁,
      aosReparamMap_inv g H ring m π₁ π₂ hsk₁ hsk₂,
      aosReparamMap_inv g H ring m π₂ π₁ hsk₂ hsk₁⟩ with p
    rcases p with ⟨r, sSim⟩
    exact congrArg (fun s => PMF.pure (some s))
      (rawAosSign_reparam_roundtrip g H ring m π₁ π₂ hsk₁ hsk₂ r sSim).symm
  · simp only [aosSignDist, hring, false_and, ↓reduceIte]

end AOSProbability

end Cslib.Crypto.Protocols.AOSRingSig
