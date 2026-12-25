/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Protocols.ShamirIBS
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RSACommonRoot
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level RSA Shamir Identity-Based Signatures

Word-level algorithms, polynomial-time and strict-PPT runtime certificates, algebraic bridges to
`Cslib.Crypto.Protocols.ShamirIBS`, zero-knowledge signing simulation, and two-fork RSA root
extraction for Shamir's RSA-based identity-based signature scheme (`ShamirIBS`, CRYPTO 1984) over
`(ZMod N)ˣ`.

## Design

* **Word encoding (`encodeSig`, `decodeSig`, `hashPoint`, `hashPointDecoder`, `challengeVal`):**
  Signatures `(t, s)` are pairs of natural-number residues encoded via `encProd encNat encNat`
  and decoded totally via `Decoder.nat.pair Decoder.nat`. Random-oracle hash points
  `(id, t, msg)` are encoded injectively via `encProd encBits (encProd encNat encBits)` so equal
  hash queries in two forked passes guarantee identical `(id, t, msg)` triples. Challenges
  `c : List Bool` map via `challengeVal c = ofBits c + 1` into `{1, ..., 2 ^ w}` so that every
  challenge and nonzero difference of challenges is coprime to `e` whenever `2 ^ w < e.minFac`.
* **Unit enforcement and `Protocols.ShamirIBS` bridge (`verifyWord`, `signCoreWord`,
  `extractKeyWord`, `nontrivialUnit`, `sampleNonceWord`):** As library-hardening guards beyond
  Shamir (CRYPTO 1984), `verifyWord` enforces `1 < pk.N`, `1 < pk.e`, `0 < c`, canonical wire
  framing `encodeSig (decodeSig sig) = sig`, canonical identity `idVal < pk.N`, nontrivial
  canonical commitment `1 < t < pk.N`, canonical response `s < pk.N`, unit conditions
  `Nat.Coprime t pk.N` and `Nat.Coprime s pk.N`, and `s ^ e ≡ idVal * t ^ c [MOD N]`, blocking
  wire-malleability, shifted-identity equivocation, `e ≤ 1` zero-query forgeries, zero-challenge
  commitment malleability, and `t = 1` cleartext key-leak or zero-query signatures while
  preserving completeness for every unit identity and bridging directly to
  `Cslib.Crypto.Protocols.ShamirIBS.Verify` over `(ZMod N)ˣ`. `sampleNonceWord` maps
  `ProbComp.sampleModNat` through `nontrivialUnit` so signing never emits `r = 1` for `2 < N` and
  remains within `5 / 2 ^ n` statistical distance of uniform `(ZMod N)ˣ`.
* **Zero-knowledge signing simulation (`simCommitWord`, `simRespondWord`, `simSignCoreWord`):**
  For `2 ≤ e` and `Nat.Coprime c e` (`k := BinaryGcd.modInv c e`, `m := (c * k - 1) / e`, so
  `c * k = e * m + 1`), `(r ^ e * idVal⁻¹ ^ k, r ^ c * idVal⁻¹ ^ m)` verifies identically without
  knowing `sk = idVal ^ d` and matches real uniform signing identically in `PMF` via the bijection
  `r ↦ r * u ^ (-(k : ℤ))` on `(ZMod N)ˣ`.
* **Two-fork key extraction (`forkExtractKeyWord`):** Applies Shamir's trick (`commonRoot` from
  `RSACommonRoot.lean`) in polynomial time on two valid `(t, s₁)`, `(t, s₂)` signatures with
  `Nat.Coprime e ((c₁ : ℤ) - c₂).natAbs`, bridging to `Cslib.Crypto.Protocols.ShamirIBS.extractKey`.

## References

* Adi Shamir, *Identity-Based Cryptosystems and Signature Schemes*, CRYPTO 1984.
* M. Bellare, C. Namprempre, G. Neven, *Security Proofs for Identity-Based Identification and
  Signature Schemes*, Journal of Cryptology, 2009.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.6.2 (Theorems 10.5–10.6, p. 416).
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Codecs, hash points, challenges, and unit conversions -/

/-- Total decoder for a signature pair `(t, s) : ℕ × ℕ`. -/
@[expose] def sigDecoder : Decoder (encProd encNat encNat) :=
  Decoder.nat.pair Decoder.nat

/-- Encode a signature residue pair `(t, s)` as a bit word. -/
@[expose] def encodeSig (sig : ℕ × ℕ) : List Bool :=
  encProd encNat encNat sig

/-- Total word decoder returning `(t, s)`. -/
@[expose] def decodeSig (word : List Bool) : ℕ × ℕ :=
  sigDecoder.decode word

@[simp] theorem decodeSig_encodeSig (sig : ℕ × ℕ) :
    decodeSig (encodeSig sig) = sig :=
  sigDecoder.decode_enc sig

/-- Injective hash point encoding `(id, t, msg)` for `H₂`. -/
@[expose] def hashPoint (id : List Bool) (t : ℕ) (msg : List Bool) : List Bool :=
  encProd encBits (encProd encNat encBits) (id, t, msg)

/-- Total decoder for `H₂` hash points `(id, t, msg)`. -/
@[expose] def hashPointDecoder : Decoder (encProd encBits (encProd encNat encBits)) :=
  Decoder.bits.pair (Decoder.nat.pair Decoder.bits)

@[simp] theorem decode_hashPoint (id : List Bool) (t : ℕ) (msg : List Bool) :
    hashPointDecoder.decode (hashPoint id t msg) = (id, t, msg) :=
  hashPointDecoder.decode_enc (id, t, msg)

theorem hashPoint_injective :
    Function.Injective
      (fun x : List Bool × ℕ × List Bool => let (id, t, msg) := x; hashPoint id t msg) := by
  intro ⟨id₁, t₁, msg₁⟩ ⟨id₂, t₂, msg₂⟩ h
  have := congrArg hashPointDecoder.decode h
  simpa using this

/-- Recover the identity component from any `H₂` query word. -/
@[expose] def idOfHashPoint (pt : List Bool) : List Bool :=
  (hashPointDecoder.decode pt).1

@[simp] theorem idOfHashPoint_hashPoint (id : List Bool) (t : ℕ) (msg : List Bool) :
    idOfHashPoint (hashPoint id t msg) = id := by
  simp [idOfHashPoint]

/-- Map a challenge bit word `c` to the positive natural challenge `ofBits c + 1`. -/
@[expose] def challengeVal (c : List Bool) : ℕ :=
  ofBits c + 1

theorem challengeVal_pos (c : List Bool) : 0 < challengeVal c :=
  Nat.succ_pos _

theorem challengeVal_le_of_length_le {c : List Bool} {w : ℕ} (hc : c.length ≤ w) :
    challengeVal c ≤ 2 ^ w := by
  unfold challengeVal
  have hlt : ofBits c < 2 ^ c.length := ofBits_lt_two_pow c
  have hpow : 2 ^ c.length ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hc
  omega

theorem coprime_challengeVal {c : List Bool} {w e : ℕ}
    (hc : c.length ≤ w) (he : 2 ^ w < e.minFac) :
    Nat.Coprime (challengeVal c) e :=
  Nat.Coprime.symm (Nat.gcd_eq_one_of_lt_minFac (challengeVal_pos c).ne'
    ((challengeVal_le_of_length_le hc).trans_lt he))

theorem coprime_sub_challengeVal {c₁ c₂ : List Bool} {w e : ℕ}
    (h₁ : c₁.length ≤ w) (h₂ : c₂.length ≤ w) (hne : ofBits c₁ ≠ ofBits c₂)
    (he : 2 ^ w < e.minFac) :
    Nat.Coprime e ((challengeVal c₁ : ℤ) - challengeVal c₂).natAbs := by
  have hc₁ : challengeVal c₁ ≤ 2 ^ w := challengeVal_le_of_length_le h₁
  have hc₂ : challengeVal c₂ ≤ 2 ^ w := challengeVal_le_of_length_le h₂
  have hnz : ((challengeVal c₁ : ℤ) - challengeVal c₂).natAbs ≠ 0 := by
    intro h0
    apply hne
    unfold challengeVal at h0
    omega
  have hlt : ((challengeVal c₁ : ℤ) - challengeVal c₂).natAbs < e.minFac := by
    have hp₁ := challengeVal_pos c₁
    have hp₂ := challengeVal_pos c₂
    omega
  exact Nat.gcd_eq_one_of_lt_minFac hnz hlt

/-- Canonical natural representative `< N` of a unit `u : (ZMod N)ˣ`. -/
@[expose] def zmodUnitToNat {N : ℕ} (u : (ZMod N)ˣ) : ℕ :=
  (u : ZMod N).val

theorem zmodUnitToNat_lt {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    zmodUnitToNat u < N :=
  ZMod.val_lt _

theorem coprime_zmodUnitToNat {N : ℕ} (u : (ZMod N)ˣ) :
    Nat.Coprime (zmodUnitToNat u) N :=
  ZMod.val_coe_unit_coprime u

theorem zmodUnitToNat_injective {N : ℕ} [NeZero N] :
    Function.Injective (zmodUnitToNat (N := N)) :=
  fun _ _ h => Units.ext (ZMod.val_injective N h)

@[simp] theorem unitOfCoprime_zmodUnitToNat {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    ZMod.unitOfCoprime (zmodUnitToNat u) (coprime_zmodUnitToNat u) = u := by
  ext
  simp [zmodUnitToNat, ZMod.coe_unitOfCoprime]

/-! ### Word-level Shamir IBS algorithms -/

/-- Word-level secret user key extraction `idVal ^ d % N`. -/
@[expose] def extractKeyWord (desc : RSADesc) (idVal : ℕ) : ℕ :=
  rsaInvert desc.modulus desc.d idVal

/-- Word-level commitment `r ^ e % N` using total `powMod`. -/
@[expose] def commitWord (N e r : ℕ) : ℕ :=
  powMod N r e

/-- Word-level response `sk * r ^ c % N` using total `powMod`. -/
@[expose] def respondWord (N sk r c : ℕ) : ℕ :=
  sk * powMod N r c % N

/-- Word-level Shamir IBS signature `(r ^ e % N, sk * r ^ c % N)`. -/
@[expose] def signCoreWord (N e sk r c : ℕ) : List Bool :=
  encodeSig (commitWord N e r, respondWord N sk r c)

/-- Word-level Shamir IBS verification enforcing `1 < pk.N`, `1 < pk.e`, `0 < c`, canonical
signature framing `encodeSig (decodeSig sig) = sig`, canonical identity `idVal < pk.N`, nontrivial
canonical commitment `1 < t < pk.N`, canonical response `s < pk.N`, unit membership
`Nat.Coprime t pk.N` and `Nat.Coprime s pk.N`, and `s ^ e ≡ idVal * t ^ c [MOD pk.N]`. -/
@[expose] def verifyWord (pk : RSAPublicKey) (idVal c : ℕ) (sig : List Bool) : Bool :=
  let ts := decodeSig sig
  decide (1 < pk.N) && decide (1 < pk.e) && decide (0 < c) && (encodeSig ts == sig) &&
    decide (idVal < pk.N) &&
    decide (1 < ts.1) && decide (ts.1 < pk.N) && decide (ts.2 < pk.N) &&
    decide (Nat.Coprime ts.1 pk.N) && decide (Nat.Coprime ts.2 pk.N) &&
    (powMod pk.N ts.2 pk.e == idVal * powMod pk.N ts.1 c % pk.N)

/-- Word-level simulated commitment `r ^ e * idVal⁻¹ ^ (c⁻¹ mod e) % N` (without knowing `sk`). -/
@[expose] def simCommitWord (N e idVal r c : ℕ) : ℕ :=
  powMod N r e * powMod N (BinaryGcd.modInv idVal N) (BinaryGcd.modInv c e) % N

/-- Word-level simulated response `r ^ c * idVal⁻¹ ^ ((c * (c⁻¹ mod e) - 1) / e) % N`. -/
@[expose] def simRespondWord (N e idVal r c : ℕ) : ℕ :=
  powMod N r c * powMod N (BinaryGcd.modInv idVal N) ((c * BinaryGcd.modInv c e - 1) / e) % N

/-- Word-level simulated Shamir IBS signature using `(simCommitWord, simRespondWord)`. -/
@[expose] def simSignCoreWord (N e idVal r c : ℕ) : List Bool :=
  encodeSig (simCommitWord N e idVal r c, simRespondWord N e idVal r c)

/-- Canonical nontrivial unit modulo `N`: keeps `r` when `1 < r`, `r < N`, and `Nat.Coprime r N`;
otherwise falls back to `2` for odd `N > 2`, `N - 1` for even `N > 2`, and `1` for `N ≤ 2`. -/
@[expose] def nontrivialUnit (N r : ℕ) : ℕ :=
  if 1 < r ∧ r < N ∧ Nat.Coprime r N then r
  else if 2 < N then if N % 2 = 1 then 2 else N - 1
  else 1

/-- Sample a nontrivial unit nonce modulo `N` in strict PPT via `sampleModNat` followed by
`nontrivialUnit`. -/
@[expose] noncomputable def sampleNonceWord (n N : ℕ) : ProbComp ℕ :=
  nontrivialUnit N <$> ProbComp.sampleModNat (n + (encNat N).length) N

/-- Ordered Shamir's trick key extraction for `c₂ < c₁`. -/
private def forkExtractStep (N e c₁ c₂ t s₁ s₂ : ℕ) : ℕ :=
  let r := commonRoot N e (c₁ - c₂) (s₁ * BinaryGcd.modInv s₂ N % N) t
  s₁ * BinaryGcd.modInv (powMod N r c₁) N % N

/-- Word-level two-fork secret-key extractor from two signatures sharing commitment `t` under
distinct challenges `c₁ ≠ c₂`. -/
def forkExtractKeyWord (N e c₁ c₂ t s₁ s₂ : ℕ) : ℕ :=
  if c₂ < c₁ then forkExtractStep N e c₁ c₂ t s₁ s₂
  else forkExtractStep N e c₂ c₁ t s₂ s₁

/-! ### Bridges to `Cslib.Crypto.Protocols.ShamirIBS` -/

theorem extractKeyWord_eq_zpow (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    extractKeyWord desc (zmodUnitToNat u) = zmodUnitToNat (u ^ desc.d) := by
  unfold extractKeyWord rsaInvert zmodUnitToNat
  have hval : ((u ^ desc.d : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val =
      (u : ZMod desc.modulus).val ^ desc.d % desc.modulus := by
    rw [Units.val_pow_eq_pow_val]
    conv_lhs =>
      rw [← ZMod.natCast_zmod_val (u : ZMod desc.modulus), ← Nat.cast_pow, ZMod.val_natCast]
  exact hval.symm

theorem commitWord_lt {N : ℕ} (hN : 0 < N) (e r : ℕ) : commitWord N e r < N := by
  simp [commitWord, powMod_of_ne_zero hN.ne', Nat.mod_lt _ hN]

theorem respondWord_lt {N : ℕ} (hN : 0 < N) (sk r c : ℕ) : respondWord N sk r c < N :=
  Nat.mod_lt _ hN

theorem simCommitWord_lt {N : ℕ} (hN : 0 < N) (e idVal r c : ℕ) :
    simCommitWord N e idVal r c < N :=
  Nat.mod_lt _ hN

theorem simRespondWord_lt {N : ℕ} (hN : 0 < N) (e idVal r c : ℕ) :
    simRespondWord N e idVal r c < N :=
  Nat.mod_lt _ hN

private theorem forkExtractStep_lt {N : ℕ} (hN : 0 < N) (e c₁ c₂ t s₁ s₂ : ℕ) :
    forkExtractStep N e c₁ c₂ t s₁ s₂ < N :=
  Nat.mod_lt _ hN

theorem forkExtractKeyWord_lt {N : ℕ} (hN : 0 < N) (e c₁ c₂ t s₁ s₂ : ℕ) :
    forkExtractKeyWord N e c₁ c₂ t s₁ s₂ < N := by
  unfold forkExtractKeyWord
  split_ifs <;> exact forkExtractStep_lt hN _ _ _ _ _ _

theorem signCoreWord_eq_sign (desc : RSADesc) (sk r : (ZMod desc.modulus)ˣ) (c : ℕ) :
    signCoreWord desc.modulus desc.e (zmodUnitToNat sk) (zmodUnitToNat r) c =
      encodeSig (zmodUnitToNat (Protocols.ShamirIBS.sign (fun _ _ _ => c) desc.e () sk () r).t,
        zmodUnitToNat (Protocols.ShamirIBS.sign (fun _ _ _ => c) desc.e () sk () r).s) := by
  have hN : desc.modulus ≠ 0 := desc.modulus_pos.ne'
  unfold signCoreWord commitWord respondWord Protocols.ShamirIBS.sign zmodUnitToNat
  rw [powMod_of_ne_zero hN, powMod_of_ne_zero hN]
  have ht : (r : ZMod desc.modulus).val ^ desc.e % desc.modulus =
      ((r ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    rw [Units.val_pow_eq_pow_val]
    conv_rhs =>
      rw [← ZMod.natCast_zmod_val (r : ZMod desc.modulus), ← Nat.cast_pow, ZMod.val_natCast]
  have hs : (sk : ZMod desc.modulus).val * ((r : ZMod desc.modulus).val ^ c % desc.modulus) %
      desc.modulus = ((sk * r ^ c : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Nat.mul_mod_mod]
    conv_rhs =>
      rw [← ZMod.natCast_zmod_val (sk : ZMod desc.modulus),
        ← ZMod.natCast_zmod_val (r : ZMod desc.modulus), ← Nat.cast_pow, ← Nat.cast_mul,
        ZMod.val_natCast]
  rw [ht, hs]

/-- Every output of `nontrivialUnit N` is coprime to `N`. -/
theorem coprime_nontrivialUnit (N r : ℕ) : Nat.Coprime (nontrivialUnit N r) N := by
  unfold nontrivialUnit
  split_ifs with h1 h2 hodd
  · exact h1.2.2
  · exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  · exact ((Nat.coprime_self_sub_right (by omega : 1 ≤ N)).mpr (Nat.coprime_one_right N)).symm
  · exact Nat.coprime_one_left N

/-- For every `2 < N`, `nontrivialUnit N r` is strictly greater than `1`. -/
theorem one_lt_nontrivialUnit {N : ℕ} (hN : 2 < N) (r : ℕ) : 1 < nontrivialUnit N r := by
  unfold nontrivialUnit
  split_ifs <;> omega

/-- For every `1 < N`, `nontrivialUnit N r` is strictly less than `N`. -/
theorem nontrivialUnit_lt {N : ℕ} (hN : 1 < N) (r : ℕ) : nontrivialUnit N r < N := by
  unfold nontrivialUnit
  split_ifs <;> omega

private theorem one_lt_zmodUnitToNat_of_ne_one {N : ℕ} [NeZero N] {u : (ZMod N)ˣ} (hu : u ≠ 1) :
    1 < zmodUnitToNat u := by
  have hN1 : 1 < N := by
    by_contra hle
    cases Nat.le_antisymm (not_lt.mp hle) (NeZero.pos N)
    exact hu (Subsingleton.elim u 1)
  have : Fact (1 < N) := ⟨hN1⟩
  have hne0 : zmodUnitToNat u ≠ 0 := fun h0 =>
    hN1.ne' ((Nat.coprime_zero_left N).mp (h0 ▸ coprime_zmodUnitToNat u))
  have hne1 : zmodUnitToNat u ≠ 1 := fun h1 =>
    hu (Units.ext (ZMod.val_injective N
      (by simpa only [Units.val_one, ZMod.val_one, zmodUnitToNat] using h1)))
  omega

/-- `nontrivialUnit N` fixes the canonical representative of every non-identity unit
`u : (ZMod N)ˣ`. -/
theorem nontrivialUnit_zmodUnitToNat {N : ℕ} {u : (ZMod N)ˣ} (hu : u ≠ 1) :
    nontrivialUnit N (zmodUnitToNat u) = zmodUnitToNat u := by
  rcases eq_or_ne N 0 with rfl | hN0
  · rcases Int.units_eq_one_or u with rfl | rfl
    · exact absurd rfl hu
    · decide
  · have : NeZero N := ⟨hN0⟩
    exact ite_eq_left ⟨one_lt_zmodUnitToNat_of_ne_one hu, zmodUnitToNat_lt u,
      coprime_zmodUnitToNat u⟩

/-- Every nonce in the support of `sampleNonceWord n N` for `2 < N` is a canonical nontrivial unit
`1 < r < N` coprime to `N`. -/
theorem mem_support_sampleNonceWord {n N r : ℕ} (hN : 2 < N)
    (hr : r ∈ (ProbComp.eval (sampleNonceWord n N)).support) :
    1 < r ∧ r < N ∧ Nat.Coprime r N := by
  simp only [sampleNonceWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
  rcases hr with ⟨m, _, rfl⟩
  exact ⟨one_lt_nontrivialUnit hN m, nontrivialUnit_lt (by omega) m, coprime_nontrivialUnit N m⟩

/-- Every RSA modulus `p * q` of distinct primes is strictly greater than `2`. -/
theorem two_lt_modulus (desc : RSADesc) : 2 < desc.modulus := by
  have hp2 : 2 ≤ desc.p := desc.hp.two_le
  have hq2 : 2 ≤ desc.q := desc.hq.two_le
  have hpq := desc.hpq
  nlinarith

/-- Word verification holds if and only if `1 < pk.N`, `1 < pk.e`, `0 < c`, `sig` is canonically
framed, `idVal < pk.N`, `1 < t < pk.N`, `s < pk.N`, `idVal`, `t`, and `s` are units modulo `pk.N`,
and `(t, s)` satisfies `Cslib.Crypto.Protocols.ShamirIBS.Verify` over `(ZMod pk.N)ˣ`. -/
theorem verifyWord_eq_true_iff_verify (pk : RSAPublicKey)
    (idVal c : ℕ) (sig : List Bool) :
    verifyWord pk idVal c sig = true ↔
      1 < pk.N ∧ 1 < pk.e ∧ 0 < c ∧ encodeSig (decodeSig sig) = sig ∧
      idVal < pk.N ∧
      1 < (decodeSig sig).1 ∧ (decodeSig sig).1 < pk.N ∧ (decodeSig sig).2 < pk.N ∧
      ∃ (hid : Nat.Coprime idVal pk.N)
        (htc : Nat.Coprime (decodeSig sig).1 pk.N)
        (hsc : Nat.Coprime (decodeSig sig).2 pk.N),
        @Protocols.ShamirIBS.Verify Unit (ZMod pk.N)ˣ Unit _
          (fun _ _ _ => c) pk.e () (ZMod.unitOfCoprime idVal hid) ()
          ⟨ZMod.unitOfCoprime (decodeSig sig).1 htc, ZMod.unitOfCoprime (decodeSig sig).2 hsc⟩ := by
  unfold verifyWord
  set ts := decodeSig sig
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, he1⟩, hc⟩, hcan⟩, hid_lt⟩, ht_gt⟩, ht⟩, hs⟩, htc⟩, hsc⟩, heq⟩
    have hN : 0 < pk.N := by omega
    have : NeZero pk.N := ⟨hN.ne'⟩
    rw [powMod_of_ne_zero hN.ne', powMod_of_ne_zero hN.ne', Nat.mul_mod_mod] at heq
    have hmod : ts.2 ^ pk.e ≡ idVal * ts.1 ^ c [MOD pk.N] := heq
    have hid : Nat.Coprime idVal pk.N :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _)
        (hmod.gcd_eq.symm.trans (hsc.pow_left pk.e))
    refine ⟨hN1, he1, hc, hcan, hid_lt, ht_gt, ht, hs, hid, htc, hsc, ?_⟩
    rw [Protocols.ShamirIBS.Verify]
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact hmod
  · rintro ⟨hN1, he1, hc, hcan, hid_lt, ht_gt, ht, hs, _, htc, hsc, hver⟩
    have hN : 0 < pk.N := by omega
    have : NeZero pk.N := ⟨hN.ne'⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, he1⟩, hc⟩, hcan⟩, hid_lt⟩, ht_gt⟩, ht⟩, hs⟩, htc⟩, hsc⟩, ?_⟩
    rw [powMod_of_ne_zero hN.ne', powMod_of_ne_zero hN.ne', Nat.mul_mod_mod]
    rw [Protocols.ShamirIBS.Verify] at hver
    have hval := congrArg Units.val hver
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hval
    exact hval

/-- Wire-level uniqueness of verifying signatures for a fixed commitment under a valid RSA key:
any two signatures accepted by `verifyWord desc.publicKey idVal c` with the same decoded
commitment `t` are bit-for-bit identical (`sig₁ = sig₂`), ruling out wire-level malleability. -/
theorem verifyWord_eq_of_commit_eq (desc : RSADesc) {idVal c : ℕ} {sig₁ sig₂ : List Bool}
    (h₁ : verifyWord desc.publicKey idVal c sig₁ = true)
    (h₂ : verifyWord desc.publicKey idVal c sig₂ = true)
    (ht : (decodeSig sig₁).1 = (decodeSig sig₂).1) :
    sig₁ = sig₂ := by
  obtain ⟨_, _, _, hcan₁, _, _, _, hs₁_lt, _, htc₁, hsc₁, hver₁⟩ :=
    (verifyWord_eq_true_iff_verify desc.publicKey idVal c sig₁).mp h₁
  obtain ⟨_, _, _, hcan₂, _, _, _, hs₂_lt, _, htc₂, hsc₂, hver₂⟩ :=
    (verifyWord_eq_true_iff_verify desc.publicKey idVal c sig₂).mp h₂
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  have htU : ZMod.unitOfCoprime (decodeSig sig₁).1 htc₁ =
      ZMod.unitOfCoprime (decodeSig sig₂).1 htc₂ := by
    ext
    simp only [ZMod.coe_unitOfCoprime, ht]
  have hsPow : ZMod.unitOfCoprime (decodeSig sig₁).2 hsc₁ ^ desc.e =
      ZMod.unitOfCoprime (decodeSig sig₂).2 hsc₂ ^ desc.e := by
    rw [Protocols.ShamirIBS.Verify] at hver₁ hver₂
    rw [hver₁, hver₂, htU]
  have hsU : ZMod.unitOfCoprime (decodeSig sig₁).2 hsc₁ =
      ZMod.unitOfCoprime (decodeSig sig₂).2 hsc₂ :=
    (rsaEval_bijective_units desc).injective hsPow
  have hsEq : (decodeSig sig₁).2 = (decodeSig sig₂).2 := by
    have hval := congrArg (fun u : (ZMod desc.modulus)ˣ => (u : ZMod desc.modulus).val) hsU
    simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hs₁_lt,
      Nat.mod_eq_of_lt hs₂_lt] using hval
  rw [← hcan₁, ← hcan₂, Prod.ext ht hsEq]

/-- `verifyWord` unconditionally rejects keys with `pk.e ≤ 1`. -/
theorem verifyWord_of_e_le_one {pk : RSAPublicKey} (he : pk.e ≤ 1) (idVal c : ℕ)
    (sig : List Bool) : verifyWord pk idVal c sig = false := by
  simp only [verifyWord, decide_eq_false (by omega : ¬ 1 < pk.e), Bool.and_false, Bool.false_and]

/-- Completeness of word-level signing and verification over `RSADesc` for `1 < desc.e`, any user
secret unit `u`, non-identity nonce `r ≠ 1`, and positive challenge `0 < c`. -/
theorem verifyWord_signCoreWord (desc : RSADesc) (he : 1 < desc.e)
    (u : (ZMod desc.modulus)ˣ) {r : (ZMod desc.modulus)ˣ} (hr : r ≠ 1) {c : ℕ} (hc : 0 < c) :
    verifyWord desc.publicKey (zmodUnitToNat (u ^ desc.e)) c
      (signCoreWord desc.modulus desc.e (zmodUnitToNat u) (zmodUnitToNat r) c) = true := by
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  have hre : r ^ desc.e ≠ 1 := fun h =>
    hr ((rsaEval_bijective_units desc).injective (h.trans (one_pow _).symm))
  rw [signCoreWord_eq_sign desc u r c, verifyWord_eq_true_iff_verify]
  simp only [decodeSig_encodeSig, Protocols.ShamirIBS.sign]
  refine ⟨desc.modulus_gt_one, he, hc, trivial,
    zmodUnitToNat_lt _, one_lt_zmodUnitToNat_of_ne_one hre, zmodUnitToNat_lt _, zmodUnitToNat_lt _,
    coprime_zmodUnitToNat _, coprime_zmodUnitToNat _, coprime_zmodUnitToNat _, ?_⟩
  simp only [unitOfCoprime_zmodUnitToNat]
  exact Protocols.ShamirIBS.verify_sign (fun _ _ _ => c) desc.e () (rfl) () r

private theorem zmodUnitToNat_unitOfCoprime {N x : ℕ} (hx : Nat.Coprime x N) :
    zmodUnitToNat (ZMod.unitOfCoprime x hx) = x % N := by
  simp only [zmodUnitToNat, ZMod.coe_unitOfCoprime, ZMod.val_natCast]

private theorem coprime_of_zmod_eq_unit {N x : ℕ} (hN : 0 < N) (hlt : x < N)
    {u : (ZMod N)ˣ} (hz : (x : ZMod N) = (u : ZMod N)) : Nat.Coprime x N := by
  have : NeZero N := ⟨hN.ne'⟩
  have hval : (u : ZMod N).val = x := by rw [← hz, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact hval ▸ ZMod.val_coe_unit_coprime u

/-- Completeness of word-level signing using `extractKeyWord desc idVal` for `1 < desc.e`, any
canonical unit identity `idVal < desc.modulus`, a nontrivial unit nonce `r % desc.modulus ≠ 1`,
and a positive challenge `0 < c`. -/
theorem verifyWord_signCoreWord_extractKey (desc : RSADesc) (he : 1 < desc.e)
    {idVal r : ℕ} (hid_lt : idVal < desc.modulus)
    (hid : Nat.Coprime idVal desc.modulus) (hr_ne : r % desc.modulus ≠ 1)
    (hr : Nat.Coprime r desc.modulus) {c : ℕ} (hc : 0 < c) :
    verifyWord desc.publicKey idVal c
      (signCoreWord desc.modulus desc.e (extractKeyWord desc idVal) r c) = true := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  have : Fact (1 < desc.modulus) := ⟨desc.modulus_gt_one⟩
  have hpow : (ZMod.unitOfCoprime idVal hid ^ desc.d) ^ desc.e = ZMod.unitOfCoprime idVal hid := by
    rw [← pow_mul, mul_comm desc.d desc.e]
    exact Units.ext (by
      simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
        ZMod.natCast_eq_natCast_iff] using rsa_pow_mul_modEq desc idVal)
  have hr_unit_ne : ZMod.unitOfCoprime r hr ≠ 1 := fun h => hr_ne <| by
    have h1 := congrArg (fun u : (ZMod desc.modulus)ˣ => (u : ZMod desc.modulus).val) h
    simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Units.val_one, ZMod.val_one] using h1
  have hsk : extractKeyWord desc idVal = zmodUnitToNat (ZMod.unitOfCoprime idVal hid ^ desc.d) := by
    simp only [extractKeyWord, rsaInvert, zmodUnitToNat, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ZMod.val_natCast]
  have hsign : signCoreWord desc.modulus desc.e (extractKeyWord desc idVal) r c =
      signCoreWord desc.modulus desc.e (zmodUnitToNat (ZMod.unitOfCoprime idVal hid ^ desc.d))
        (zmodUnitToNat (ZMod.unitOfCoprime r hr)) c := by
    have hrpow (k : ℕ) : (r % desc.modulus) ^ k % desc.modulus = r ^ k % desc.modulus :=
      (Nat.mod_modEq r desc.modulus).pow k
    simp only [signCoreWord, commitWord, respondWord, hsk, zmodUnitToNat_unitOfCoprime,
      powMod_of_ne_zero hN.ne', hrpow]
  have hv := verifyWord_signCoreWord desc he (ZMod.unitOfCoprime idVal hid ^ desc.d) hr_unit_ne hc
  rw [hpow, zmodUnitToNat_unitOfCoprime, Nat.mod_eq_of_lt hid_lt] at hv
  rwa [hsign]

/-- End-to-end completeness across the entire support of `sampleNonceWord n desc.modulus`: every
sampled nonce produces a signature accepted by `verifyWord` for `1 < desc.e`, any canonical unit
identity `idVal < desc.modulus` (covering every unit returned by `realH1Query`), and any positive
challenge `0 < c`. -/
theorem verifyWord_signCoreWord_of_mem_support_sampleNonceWord (desc : RSADesc) (he : 1 < desc.e)
    {idVal : ℕ} (hid_lt : idVal < desc.modulus)
    (hid : Nat.Coprime idVal desc.modulus) {n r c : ℕ}
    (hr : r ∈ (ProbComp.eval (sampleNonceWord n desc.modulus)).support) (hc : 0 < c) :
    verifyWord desc.publicKey idVal c
      (signCoreWord desc.modulus desc.e (extractKeyWord desc idVal) r c) = true := by
  obtain ⟨hr_gt, hr_lt, hr_cop⟩ := mem_support_sampleNonceWord (two_lt_modulus desc) hr
  exact verifyWord_signCoreWord_extractKey desc he hid_lt hid
    (by rw [Nat.mod_eq_of_lt hr_lt]; omega) hr_cop hc

/-! ### Zero-knowledge simulation identity and PMF equality -/

private theorem modInv_zmod_eq_inv {N : ℕ} (hN : 0 < N) {x : ℕ} (hx : Nat.Coprime x N) :
    (BinaryGcd.modInv x N : ZMod N) = ((ZMod.unitOfCoprime x hx)⁻¹ : (ZMod N)ˣ) := by
  have : NeZero N := ⟨hN.ne'⟩
  exact Units.inv_eq_of_mul_eq_one_right (by
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact BinaryGcd.mul_modInv_modEq_one hN hx) |>.symm

/-- Exact identity coupling real signing at shifted randomness `r * u ^ (-(k : ℤ))` with the
keyless simulator `simSignCoreWord` at `r`. -/
theorem signCoreWord_eq_simSignCoreWord (desc : RSADesc) (he : 2 ≤ desc.e)
    {c : ℕ} (hc : Nat.Coprime c desc.e) (u r : (ZMod desc.modulus)ˣ) :
    signCoreWord desc.modulus desc.e (zmodUnitToNat u)
        (zmodUnitToNat (r * u ^ (-(BinaryGcd.modInv c desc.e : ℤ)))) c =
      simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e)) (zmodUnitToNat r) c := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  set k := BinaryGcd.modInv c desc.e
  set m := (c * k - 1) / desc.e
  have hbez : c * k = desc.e * m + 1 := mul_modInv_eq_mul_div_add_one he hc
  set idVal := zmodUnitToNat (u ^ desc.e)
  have hInv : (BinaryGcd.modInv idVal desc.modulus : ZMod desc.modulus) =
      ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) := by
    simpa only [idVal, unitOfCoprime_zmodUnitToNat] using
      modInv_zmod_eq_inv hN (coprime_zmodUnitToNat (u ^ desc.e))
  set r' := r * u ^ (-(k : ℤ))
  have ht_units : r' ^ desc.e = r ^ desc.e * ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) ^ k := by
    rw [mul_pow, ← zpow_natCast (u ^ (-(k : ℤ))) desc.e, ← zpow_mul,
      mul_comm (-(k : ℤ)) desc.e, zpow_mul, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
  have hs_units : u * r' ^ c =
      r ^ c * ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) ^ m := by
    have hpow : u * (u ^ (-(k : ℤ))) ^ c = ((u ^ desc.e)⁻¹ : (ZMod desc.modulus)ˣ) ^ m := by
      have hexp : (1 : ℤ) + -(k : ℤ) * c = -(m : ℤ) * desc.e := by
        have hz : (c : ℤ) * k = desc.e * m + 1 := by exact_mod_cast hbez
        rw [neg_mul, neg_mul, mul_comm (k : ℤ) c, mul_comm (m : ℤ) desc.e]
        omega
      rw [← zpow_natCast (u ^ (-(k : ℤ))) c, ← zpow_mul, ← zpow_one_add, hexp, mul_comm,
        zpow_mul, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    rw [mul_pow, mul_left_comm, hpow]
  have hcast_eq : ∀ {a b : ℕ} {x y : (ZMod desc.modulus)ˣ},
      (a : ZMod desc.modulus) = x → (b : ZMod desc.modulus) = y → x = y →
      a % desc.modulus = b % desc.modulus := fun ha hb hxy => by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast, ha, hb, hxy]
  have ht_nat : commitWord desc.modulus desc.e (zmodUnitToNat r') =
      simCommitWord desc.modulus desc.e idVal (zmodUnitToNat r) c := by
    simp only [commitWord, simCommitWord, powMod_of_ne_zero hN.ne', Nat.mod_mul_mod,
      Nat.mul_mod_mod]
    exact hcast_eq
      (by simp only [Nat.cast_pow, zmodUnitToNat, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val])
      (by simp only [Nat.cast_mul, Nat.cast_pow, hInv, zmodUnitToNat, ZMod.natCast_zmod_val,
        Units.val_mul, Units.val_pow_eq_pow_val, k]) ht_units
  have hs_nat : respondWord desc.modulus (zmodUnitToNat u) (zmodUnitToNat r') c =
      simRespondWord desc.modulus desc.e idVal (zmodUnitToNat r) c := by
    simp only [respondWord, simRespondWord, powMod_of_ne_zero hN.ne', Nat.mul_mod_mod,
      Nat.mod_mul_mod]
    exact hcast_eq
      (by simp only [Nat.cast_mul, Nat.cast_pow, zmodUnitToNat, ZMod.natCast_zmod_val,
        Units.val_mul, Units.val_pow_eq_pow_val])
      (by simp only [Nat.cast_mul, Nat.cast_pow, hInv, zmodUnitToNat, ZMod.natCast_zmod_val,
        Units.val_mul, Units.val_pow_eq_pow_val, m, k]) hs_units
  rw [signCoreWord, simSignCoreWord, ht_nat, hs_nat]

/-- Under uniform `r ← (ZMod N)ˣ`, keyless `simSignCoreWord` has the exact same output law as real
signing with secret key `u`. -/
theorem pmf_simSignCoreWord_eq_signCoreWord (desc : RSADesc) (he : 2 ≤ desc.e)
    {c : ℕ} (hc : Nat.Coprime c desc.e) (u : (ZMod desc.modulus)ˣ) :
    (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map
        (fun r => simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e))
          (zmodUnitToNat r) c) =
      (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map
        (fun r => signCoreWord desc.modulus desc.e (zmodUnitToNat u) (zmodUnitToNat r) c) := by
  conv_rhs =>
    rw [← Probability.PMF.uniformOfFintype_map_equiv
      (Equiv.mulRight (u ^ (-(BinaryGcd.modInv c desc.e : ℤ)))), PMF.map_comp]
  exact congrArg (PMF.map · _)
    (funext fun r => (signCoreWord_eq_simSignCoreWord desc he hc u r).symm)

/-- Keyless simulated signatures pass `verifyWord` whenever `2 ≤ desc.e`, `Nat.Coprime c desc.e`,
and the shifted randomness `r * u ^ (-c⁻¹ mod e)` is non-identity. -/
theorem verifyWord_simSignCoreWord (desc : RSADesc) (he : 2 ≤ desc.e)
    {c : ℕ} (hc : Nat.Coprime c desc.e) (u : (ZMod desc.modulus)ˣ) {r : (ZMod desc.modulus)ˣ}
    (hr : r * u ^ (-(BinaryGcd.modInv c desc.e : ℤ)) ≠ 1) :
    verifyWord desc.publicKey (zmodUnitToNat (u ^ desc.e)) c
      (simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e)) (zmodUnitToNat r) c) =
      true := by
  have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_left] at hc
    omega
  rw [← signCoreWord_eq_simSignCoreWord desc he hc u r]
  exact verifyWord_signCoreWord desc (by omega) u hr hc_pos

/-! ### Two-fork secret key extraction -/

private theorem forkExtractStep_pow_modEq {N e c₁ c₂ t s₁ s₂ idVal : ℕ} (hN : 0 < N)
    (hlt : c₂ < c₁) (hcop : Nat.Coprime e (c₁ - c₂)) (ht : Nat.Coprime t N)
    (hs₁ : Nat.Coprime s₁ N) (hs₂ : Nat.Coprime s₂ N) (hid : Nat.Coprime idVal N)
    (h₁ : s₁ ^ e ≡ idVal * t ^ c₁ [MOD N]) (h₂ : s₂ ^ e ≡ idVal * t ^ c₂ [MOD N]) :
    Nat.Coprime (forkExtractStep N e c₁ c₂ t s₁ s₂) N ∧
      forkExtractStep N e c₁ c₂ t s₁ s₂ ^ e ≡ idVal [MOD N] := by
  have : NeZero N := ⟨hN.ne'⟩
  set S₁ := ZMod.unitOfCoprime s₁ hs₁
  set S₂ := ZMod.unitOfCoprime s₂ hs₂
  set T := ZMod.unitOfCoprime t ht
  set I := ZMod.unitOfCoprime idVal hid
  set w := s₁ * BinaryGcd.modInv s₂ N % N
  have hw_zmod : (w : ZMod N) = ((S₁ * S₂⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    simp only [w, ZMod.natCast_mod, Nat.cast_mul, modInv_zmod_eq_inv hN hs₂, S₁, S₂,
      Units.val_mul, ZMod.coe_unitOfCoprime]
  have hw_cop : Nat.Coprime w N := coprime_of_zmod_eq_unit hN (Nat.mod_lt _ hN) hw_zmod
  have hEq₁ : S₁ ^ e = I * T ^ c₁ := Units.ext (by
    simpa only [S₁, I, T, Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] using h₁)
  have hEq₂ : S₂ ^ e = I * T ^ c₂ := Units.ext (by
    simpa only [S₂, I, T, Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] using h₂)
  have hw_units : (S₁ * S₂⁻¹) ^ e = T ^ (c₁ - c₂) := by
    rw [mul_pow, inv_pow, hEq₁, hEq₂, mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
    exact (eq_mul_inv_iff_mul_eq.mpr (by rw [← pow_add, Nat.sub_add_cancel hlt.le])).symm
  have hw_mod : w ^ e ≡ t ^ (c₁ - c₂) [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, hw_zmod,
      ← Units.val_pow_eq_pow_val, hw_units, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  set r := commonRoot N e (c₁ - c₂) w t
  have hr_cop : Nat.Coprime r N := commonRoot_coprime hN hcop hw_cop ht hw_mod
  have hr_mod : r ^ e ≡ t [MOD N] := commonRoot_pow_modEq_right hN hcop hw_cop hw_mod
  set R := ZMod.unitOfCoprime r hr_cop
  have hRe : R ^ e = T := Units.ext (by
    simpa only [R, T, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
      ZMod.natCast_eq_natCast_iff] using hr_mod)
  have hrc₁_cop : Nat.Coprime (powMod N r c₁) N := by
    rw [powMod_of_ne_zero hN.ne']
    exact (Nat.mod_modEq (r ^ c₁) N).gcd_eq.trans (hr_cop.pow_left c₁)
  have hrc₁_eq : ZMod.unitOfCoprime (powMod N r c₁) hrc₁_cop = R ^ c₁ := Units.ext (by
    simp only [powMod_of_ne_zero hN.ne', R, ZMod.coe_unitOfCoprime, ZMod.natCast_mod, Nat.cast_pow,
      Units.val_pow_eq_pow_val])
  have hsk_zmod : (forkExtractStep N e c₁ c₂ t s₁ s₂ : ZMod N) =
      ((S₁ * (R ^ c₁)⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    have hinv := modInv_zmod_eq_inv hN hrc₁_cop
    rw [hrc₁_eq] at hinv
    simp only [forkExtractStep, w, r, ZMod.natCast_mod, Nat.cast_mul, hinv, S₁, Units.val_mul,
      ZMod.coe_unitOfCoprime]
  refine ⟨coprime_of_zmod_eq_unit hN (forkExtractStep_lt hN e c₁ c₂ t s₁ s₂) hsk_zmod, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, hsk_zmod, ← Units.val_pow_eq_pow_val,
    mul_pow, inv_pow, hEq₁, pow_right_comm, hRe, mul_inv_cancel_right, ZMod.coe_unitOfCoprime]

/-- Two-fork key extraction recovers a unit `e`-th root of `idVal` modulo `N`. -/
theorem forkExtractKeyWord_pow_modEq {N e c₁ c₂ t s₁ s₂ idVal : ℕ} (hN : 0 < N)
    (hne : c₁ ≠ c₂) (hcop : Nat.Coprime e ((c₁ : ℤ) - c₂).natAbs)
    (ht : Nat.Coprime t N) (hs₁ : Nat.Coprime s₁ N) (hs₂ : Nat.Coprime s₂ N)
    (hid : Nat.Coprime idVal N)
    (h₁ : s₁ ^ e ≡ idVal * t ^ c₁ [MOD N]) (h₂ : s₂ ^ e ≡ idVal * t ^ c₂ [MOD N]) :
    Nat.Coprime (forkExtractKeyWord N e c₁ c₂ t s₁ s₂) N ∧
      forkExtractKeyWord N e c₁ c₂ t s₁ s₂ ^ e ≡ idVal [MOD N] := by
  unfold forkExtractKeyWord
  split_ifs with hlt
  · have habs : ((c₁ : ℤ) - c₂).natAbs = c₁ - c₂ := by omega
    rw [habs] at hcop
    exact forkExtractStep_pow_modEq hN hlt hcop ht hs₁ hs₂ hid h₁ h₂
  · have hgt : c₁ < c₂ := by omega
    have habs : ((c₁ : ℤ) - c₂).natAbs = c₂ - c₁ := by omega
    rw [habs] at hcop
    exact forkExtractStep_pow_modEq hN hgt hcop ht hs₂ hs₁ hid h₂ h₁

/-- Unwrapping the blinding unit `u` from an extracted root `sk` with `sk ^ e ≡ y * u ^ e [MOD N]`
recovers the exact RSA preimage `x` when `y ≡ x ^ e [MOD N]`. -/
theorem unblind_eq_of_pow_modEq (desc : RSADesc) {sk u x y : ℕ}
    (hx : x < desc.modulus) (hsk : Nat.Coprime sk desc.modulus) (hu : Nat.Coprime u desc.modulus)
    (hy : (y : ZMod desc.modulus) = (x : ZMod desc.modulus) ^ desc.e)
    (heq : sk ^ desc.e ≡ y * u ^ desc.e [MOD desc.modulus]) :
    sk * BinaryGcd.modInv u desc.modulus % desc.modulus = x := by
  have hN := desc.modulus_pos
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  have hx_cop : Nat.Coprime x desc.modulus := by
    have hprod : Nat.Coprime (y * u ^ desc.e) desc.modulus :=
      heq.gcd_eq.symm.trans (hsk.pow_left _)
    have hy_cop : Nat.Coprime y desc.modulus :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_right _ _) hprod
    have hxpow : (x ^ desc.e : ℕ) ≡ y [MOD desc.modulus] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, hy]
    exact (Nat.coprime_pow_left_iff desc.e_pos x desc.modulus).mp
      (hxpow.gcd_eq.trans hy_cop)
  set U := ZMod.unitOfCoprime u hu
  set X := ZMod.unitOfCoprime x hx_cop
  set SK := ZMod.unitOfCoprime sk hsk
  have hRe : (SK * U⁻¹) ^ desc.e = X ^ desc.e := Units.ext (by
    have hheq : (sk : ZMod desc.modulus) ^ desc.e =
        (x : ZMod desc.modulus) ^ desc.e * (u : ZMod desc.modulus) ^ desc.e := by
      simpa only [Nat.cast_pow, Nat.cast_mul, hy] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq
    have hU : (u : ZMod desc.modulus) ^ desc.e *
        ((U⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) ^ desc.e = 1 := by
      rw [← mul_pow, ← ZMod.coe_unitOfCoprime u hu, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_pow]
    simp only [SK, X, mul_pow, Units.val_pow_eq_pow_val, Units.val_mul, ZMod.coe_unitOfCoprime,
      hheq, mul_assoc, hU, mul_one])
  have hRX : SK * U⁻¹ = X := (rsaEval_bijective_units desc).injective hRe
  have hz : ((sk * BinaryGcd.modInv u desc.modulus % desc.modulus : ℕ) : ZMod desc.modulus) =
      (x : ZMod desc.modulus) := by
    have hval := congrArg Units.val hRX
    simp only [SK, U, X, Units.val_mul, ZMod.coe_unitOfCoprime] at hval
    simpa only [ZMod.natCast_mod, Nat.cast_mul, modInv_zmod_eq_inv hN hu] using hval
  have hval := congrArg ZMod.val hz
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hN),
    Nat.mod_eq_of_lt hx] at hval

/-! ### Polynomial-time and strict-PPT certificates -/

@[fun_prop]
theorem computableInPolyTime_encodeSig :
    ComputableInPolyTime encodeSig (encProd encNat encNat) encBits :=
  (ComputableInPolyTime.id' (encIn := encProd encNat encNat)).encoding_comp

@[fun_prop]
theorem computableInPolyTime_decodeSig :
    ComputableInPolyTime decodeSig encBits (encProd encNat encNat) :=
  sigDecoder.computableInPolyTime

@[fun_prop]
theorem computableInPolyTime_hashPoint {α : Type} {enc : α ↪ List Bool}
    {id : α → List Bool} {t : α → ℕ} {msg : α → List Bool}
    (hid : ComputableInPolyTime id enc encBits)
    (ht : ComputableInPolyTime t enc encNat)
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a => hashPoint (id a) (t a) (msg a)) enc encBits :=
  (hid.prod (ht.prod hmsg)).encoding_comp

@[fun_prop]
theorem computableInPolyTime_idOfHashPoint :
    ComputableInPolyTime idOfHashPoint encBits encBits :=
  hashPointDecoder.computableInPolyTime.fst'

@[fun_prop]
theorem computableInPolyTime_challengeVal {α : Type} {enc : α ↪ List Bool}
    {c : α → List Bool} (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun a => challengeVal (c a)) enc encNat :=
  ComputableInPolyTime.binary_add' (ComputableInPolyTime.bitsToNat.comp hc)
    (ComputableInPolyTime.const 1)

@[fun_prop]
theorem computableInPolyTime_commitWord {α : Type} {enc : α ↪ List Bool}
    {N e r : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => commitWord (N a) (e a) (r a)) enc encNat :=
  computableInPolyTime_powMod hN hr he

@[fun_prop]
theorem computableInPolyTime_respondWord {α : Type} {enc : α ↪ List Bool}
    {N sk r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (hsk : ComputableInPolyTime sk enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => respondWord (N a) (sk a) (r a) (c a)) enc encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hsk (computableInPolyTime_powMod hN hr hc)) hN

@[fun_prop]
theorem computableInPolyTime_signCoreWord {α : Type} {enc : α ↪ List Bool}
    {N e sk r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hsk : ComputableInPolyTime sk enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => signCoreWord (N a) (e a) (sk a) (r a) (c a)) enc encBits :=
  computableInPolyTime_encodeSig.comp
    ((computableInPolyTime_commitWord hN he hr).prod
      (computableInPolyTime_respondWord hN hsk hr hc))

@[fun_prop]
theorem computableInPolyTime_verifyWord {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {idVal c : α → ℕ} {sig : α → List Bool}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hid : ComputableInPolyTime idVal enc encNat)
    (hc : ComputableInPolyTime c enc encNat)
    (hsig : ComputableInPolyTime sig enc encBits) :
    ComputableInPolyTime (fun a => verifyWord (pk a) (idVal a) (c a) (sig a)) enc encBool := by
  have hpkP : ComputableInPolyTime (fun a => ((pk a).N, (pk a).e)) enc (encProd encNat encNat) :=
    (ComputableInPolyTime.of_eq (f := fun p : RSAPublicKey => (p.N, p.e))
      (encIn := encRSAPublicKey) (encOut := encProd encNat encNat) encRSAPublicKey_apply).comp hpk
  have hN : ComputableInPolyTime (fun a => (pk a).N) enc encNat := hpkP.fst'
  have he : ComputableInPolyTime (fun a => (pk a).e) enc encNat := hpkP.snd'
  have hts := computableInPolyTime_decodeSig.comp hsig
  have h1 : ComputableInPolyTime (fun a => (decodeSig (sig a)).1) enc encNat := hts.fst'
  have h2 : ComputableInPolyTime (fun a => (decodeSig (sig a)).2) enc encNat := hts.snd'
  have _ : ComputableInPolyTime (fun a => encodeSig (decodeSig (sig a))) enc encBits :=
    computableInPolyTime_encodeSig.comp hts
  have _ := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) hN
  have _ := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) he
  have _ := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hc
  have _ := ComputableInPolyTime.binary_lt' hid hN
  have _ := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1) h1
  have _ := ComputableInPolyTime.binary_lt' h1 hN
  have _ := ComputableInPolyTime.binary_lt' h2 hN
  have _ := ComputableInPolyTime.binary_gcd' h1 hN
  have _ := ComputableInPolyTime.binary_gcd' h2 hN
  have _ := ComputableInPolyTime.beq (computableInPolyTime_powMod hN h2 he)
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hid (computableInPolyTime_powMod hN h1 hc)) hN)
  polytime [verifyWord, Nat.Coprime]

@[fun_prop]
theorem computableInPolyTime_simCommitWord {α : Type} {enc : α ↪ List Bool}
    {N e idVal r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hid : ComputableInPolyTime idVal enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime
      (fun a => simCommitWord (N a) (e a) (idVal a) (r a) (c a)) enc encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (computableInPolyTime_powMod hN hr he)
      (computableInPolyTime_powMod hN (ComputableInPolyTime.binary_modInv' hid hN)
        (ComputableInPolyTime.binary_modInv' hc he))) hN

@[fun_prop]
theorem computableInPolyTime_simRespondWord {α : Type} {enc : α ↪ List Bool}
    {N e idVal r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hid : ComputableInPolyTime idVal enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime
      (fun a => simRespondWord (N a) (e a) (idVal a) (r a) (c a)) enc encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (computableInPolyTime_powMod hN hr hc)
      (computableInPolyTime_powMod hN (ComputableInPolyTime.binary_modInv' hid hN)
        (ComputableInPolyTime.binary_div'
          (ComputableInPolyTime.binary_sub'
            (ComputableInPolyTime.binary_mul' hc (ComputableInPolyTime.binary_modInv' hc he))
            (ComputableInPolyTime.const 1)) he))) hN

@[fun_prop]
theorem computableInPolyTime_simSignCoreWord {α : Type} {enc : α ↪ List Bool}
    {N e idVal r c : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hid : ComputableInPolyTime idVal enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime
      (fun a => simSignCoreWord (N a) (e a) (idVal a) (r a) (c a)) enc encBits :=
  computableInPolyTime_encodeSig.comp
    ((computableInPolyTime_simCommitWord hN he hid hr hc).prod
      (computableInPolyTime_simRespondWord hN he hid hr hc))

private theorem computableInPolyTime_forkExtractStep {α : Type} {enc : α ↪ List Bool}
    {N e c₁ c₂ t s₁ s₂ : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hc₁ : ComputableInPolyTime c₁ enc encNat)
    (hc₂ : ComputableInPolyTime c₂ enc encNat) (ht : ComputableInPolyTime t enc encNat)
    (hs₁ : ComputableInPolyTime s₁ enc encNat) (hs₂ : ComputableInPolyTime s₂ enc encNat) :
    ComputableInPolyTime
      (fun a => forkExtractStep (N a) (e a) (c₁ a) (c₂ a) (t a) (s₁ a) (s₂ a)) enc encNat :=
  let hr := computableInPolyTime_commonRoot hN he (ComputableInPolyTime.binary_sub' hc₁ hc₂)
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hs₁ (ComputableInPolyTime.binary_modInv' hs₂ hN)) hN) ht
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hs₁
      (ComputableInPolyTime.binary_modInv' (computableInPolyTime_powMod hN hr hc₁) hN)) hN

@[fun_prop]
theorem computableInPolyTime_forkExtractKeyWord {α : Type} {enc : α ↪ List Bool}
    {N e c₁ c₂ t s₁ s₂ : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat) (hc₁ : ComputableInPolyTime c₁ enc encNat)
    (hc₂ : ComputableInPolyTime c₂ enc encNat) (ht : ComputableInPolyTime t enc encNat)
    (hs₁ : ComputableInPolyTime s₁ enc encNat) (hs₂ : ComputableInPolyTime s₂ enc encNat) :
    ComputableInPolyTime
      (fun a => forkExtractKeyWord (N a) (e a) (c₁ a) (c₂ a) (t a) (s₁ a) (s₂ a))
      enc encNat :=
  ComputableInPolyTime.ite_decide (ComputableInPolyTime.binary_lt' hc₂ hc₁)
    (computableInPolyTime_forkExtractStep hN he hc₁ hc₂ ht hs₁ hs₂)
    (computableInPolyTime_forkExtractStep hN he hc₂ hc₁ ht hs₂ hs₁)

/-- `nontrivialUnit` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nontrivialUnit {α : Type} {enc : α ↪ List Bool}
    {N r : α → ℕ} (hN : ComputableInPolyTime N enc encNat)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => nontrivialUnit (N a) (r a)) enc encNat := by
  have _ := @ComputableInPolyTime.binary_gcd'
  realize_ppt [nontrivialUnit, Nat.Coprime]

@[fun_prop]
theorem isPPTOn_sampleNonceWord {α : Type} {enc : α ↪ List Bool}
    {n N : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hN : ComputableInPolyTime N enc encNat) :
    IsPPTOn enc encNat (fun a => sampleNonceWord (n a) (N a)) := by
  have _ := @isPPTOn_sampleModNat
  have _ : ComputableInPolyTime (fun a => (encNat (N a)).length) enc encUnary :=
    ComputableInPolyTime.length_bits_comp hN.encoding_comp
  realize_ppt [sampleNonceWord]

/-! ### Statistical closeness for unit-nonce sampling -/

private theorem closeTo_uniform_nontrivialUnit (N : ℕ) [NeZero N] :
    CloseTo ((PMF.uniformOfFintype (ZMod N)).map fun x => nontrivialUnit N x.val)
      ((PMF.uniformOfFintype (ZMod N)ˣ).map zmodUnitToNat)
      (((N - N.totient + 1 : ℕ) : ℝ≥0∞) / N) := by
  classical
  let U : Finset (ZMod N)ˣ := Finset.univ.erase 1
  let S : Finset (ZMod N) := U.image Units.val
  have hSc : Sᶜ.card = N - N.totient + 1 := by
    finset_card [Nat.totient_pos.mpr (NeZero.pos N), Nat.totient_le N, ZMod.card N,
      ZMod.card_units_eq_totient N, Units.val_injective (α := ZMod N)]
  intro E
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype, ← Finset.sum_add_sum_compl S]
  refine add_le_add ?_
    ((Finset.sum_le_sum fun _ _ => Set.indicator_apply_le fun _ => le_rfl).trans_eq <| by
      simp only [PMF.uniformOfFintype_apply, ZMod.card, Finset.sum_const, nsmul_eq_mul,
        ← div_eq_mul_inv, hSc])
  rw [Finset.sum_image (fun _ _ _ _ h => Units.val_injective h)]
  refine (Finset.sum_le_sum fun u hu => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ U))
  simp only [Set.indicator_apply, Set.mem_preimage,
    show nontrivialUnit N (u : ZMod N).val = zmodUnitToNat u from
      nontrivialUnit_zmodUnitToNat (Finset.mem_erase.mp hu).1,
    PMF.uniformOfFintype_apply, ZMod.card, ZMod.card_units_eq_totient]
  split_ifs
  · exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.totient_le N))
  · exact le_rfl

/-- Replacing uniform units in `(ZMod N)ˣ` (encoded as `zmodUnitToNat`) with `sampleNonceWord`
costs at most `5 / 2 ^ n` in statistical distance when `p, q` have at least `n` bits. -/
theorem closeTo_sampleNonceWord_uniform (desc : RSADesc) (n : ℕ)
    (hpn : n ≤ desc.p.size) (hqn : n ≤ desc.q.size) :
    CloseTo (ProbComp.eval (sampleNonceWord n desc.modulus))
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map zmodUnitToNat)
      (5 / 2 ^ n : ℝ≥0) := by
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  have h4 : (((desc.modulus - desc.modulus.totient + 1 : ℕ) : ℝ≥0∞) / desc.modulus) ≤
      ((4 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr desc.modulus_pos.ne'),
      ENNReal.coe_natCast] using
      ENNReal.coe_le_coe.mpr (sub_totient_add_one_div_le desc.hp desc.hq desc.hpq hpn hqn)
  have hmap : ((ProbComp.eval (ProbComp.sampleModNat (desc.modulus.size + n)
      desc.modulus)).map (Nat.cast : ℕ → ZMod desc.modulus)).map
      (fun x : ZMod desc.modulus => nontrivialUnit desc.modulus x.val) =
      ProbComp.eval (sampleNonceWord n desc.modulus) := by
    rw [sampleNonceWord, ProbComp.eval_map, Encoding.encNat_apply, ← Nat.size_eq_bits_len,
      Nat.add_comm n, ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1 with x
    simp only [Function.comp_def, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.mod_lt _ desc.modulus_pos)]
  refine ((hmap ▸ (closeTo_uniform_sampleModNat_residue desc.modulus n).symm.map
      (fun x : ZMod desc.modulus => nontrivialUnit desc.modulus x.val)).trans
      (closeTo_uniform_nontrivialUnit desc.modulus)).mono ?_
  calc (1 : ℝ≥0∞) / 2 ^ n + ((desc.modulus - desc.modulus.totient + 1 : ℕ) : ℝ≥0∞) / desc.modulus
      ≤ ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((4 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
          ENNReal.coe_ofNat]
        exact add_le_add le_rfl h4
    _ = (5 / 2 ^ n : ℝ≥0) := by
        rw [← ENNReal.coe_add]
        congr 1
        ring

end Cslib.Crypto.ShamirIBS
