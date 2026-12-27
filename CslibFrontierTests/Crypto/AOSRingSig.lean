/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.AOSRingSig.Concrete

/-!
# Tests for CDS-Style and Homogeneous Schnorr AOS Ring Signatures

Executable `decide` and `PMF` regression tests over `ZMod 7`, `ZMod 11`, and `ZMod 7 × ZMod 7` for
`Cslib.Crypto.Protocols.AOSRingSig` and `CslibFrontier.Crypto.Protocols.AOSRingSig.Concrete`,
exercising:
* positive completeness across all three signers of valid distinct non-identity subgroup rings over
  `ZMod 7`, `ZMod 11`, and `⟨(1, 0)⟩ ≤ ZMod 7 × ZMod 7`, plus `PMF` support soundness,
  `⟨g⟩`-commitment invariance, and zero-advantage game anonymity;
* negative rejection boundaries for empty rings (`n = 0`), zero generators (`g = 0`), identity ring
  members (`ring i = 0`), non-subgroup decoy keys (`(0, 1) ∉ ⟨(1, 0)⟩`), duplicate ring keys,
  cyclic-rotation forgeries under position-indexed `aosStep`, wrong secret keys, and tampered
  challenges or seeds.
-/

public section

namespace CslibFrontierTests.Crypto.AOSRingSig

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.AOSRingSig

/-- Toy algebraic hash combining the ring, message, and commitments mod `q`. -/
@[expose] def toyHashCDS (q : ℕ) (ring : Fin 3 → ZMod q) (m : ZMod q)
    (commits : Fin 3 → ZMod q) : ZMod q :=
  m + ∑ i : Fin 3, (i.val + 1 : ℕ) * (ring i + commits i)

/-- Toy position-indexed algebraic chain hash for `n = 3` AOS cyclic ring signatures. -/
@[expose] def toyHashAOS (q : ℕ) (ring : Fin 3 → ZMod q) (m : ZMod q) (idx : Fin 3)
    (rElem : ZMod q) : ZMod q :=
  m + ((idx.val + 1 : ℕ) : ZMod q) * rElem + ∑ i : Fin 3, (i.val + 1 : ℕ) * ring i

/-- Concrete `3`-member secret keys over `ZMod 7`. -/
@[expose] def sks7 : Fin 3 → ZMod 7 := ![2, 5, 4]

/-- Concrete `3`-member valid public key ring over `ZMod 7` with generator `g = 3`. -/
@[expose] def ring7 : Fin 3 → ZMod 7 := fun i => sks7 i • (3 : ZMod 7)

/-- Concrete `3`-member secret keys over `ZMod 11`. -/
@[expose] def sks11 : Fin 3 → ZMod 11 := ![3, 7, 9]

/-- Concrete `3`-member valid public key ring over `ZMod 11` with generator `g = 2`. -/
@[expose] def ring11 : Fin 3 → ZMod 11 := fun i => sks11 i • (2 : ZMod 11)

/-- Sample simulated challenges for CDS signer `0` over `ZMod 7`. -/
@[expose] def cSimZero7 : {i : Fin 3 // i ≠ 0} → ZMod 7 :=
  fun j => (Fin.val (Subtype.val j) : ZMod 7)

/-- Sample simulated responses for CDS signer `0` over `ZMod 7`. -/
@[expose] def sSimZero7 : {i : Fin 3 // i ≠ 0} → ZMod 7 :=
  fun j => (Fin.val (Subtype.val j) + 2 : ZMod 7)

/-- Sample simulated challenges for any signer `π` over `ZMod 7`. -/
@[expose] def cSim7 (π : Fin 3) : {i : Fin 3 // i ≠ π} → ZMod 7 :=
  fun j => (Fin.val (Subtype.val j) + 1 : ZMod 7)

/-- Sample simulated responses for any signer `π` over `ZMod 7`. -/
@[expose] def sSim7 (π : Fin 3) : {i : Fin 3 // i ≠ π} → ZMod 7 :=
  fun j => (2 * Fin.val (Subtype.val j) + 1 : ZMod 7)

/-- Raw unvalidated CDS signature constructor used to craft candidate forgeries on invalid rings. -/
@[expose] def craftRawCDS {q n : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : (Fin n → G) → M → (Fin n → G) → ZMod q) (ring : Fin n → G) (m : M)
    (π : Fin n) (sk r : ZMod q) (cSim sSim : {i : Fin n // i ≠ π} → ZMod q) :
    RingSig G q n where
  commit := signCommit g ring π r cSim sSim
  chal i := if hi : i = π then signChalPi g H ring m π r cSim sSim else cSim ⟨i, hi⟩
  resp i := if hi : i = π then r + signChalPi g H ring m π r cSim sSim * sk else sSim ⟨i, hi⟩

/-- Raw unvalidated AOS signature constructor used to craft candidate forgeries on invalid rings. -/
@[expose] def craftRawAOS {q n : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : (Fin n → G) → M → Fin n → G → ZMod q) (ring : Fin n → G) (m : M)
    (π : Fin n) (sk r : ZMod q) (sSim : {i : Fin n // i ≠ π} → ZMod q) :
    CyclicSig q n where
  c0 := aosSeedC0 g H ring m π r sSim
  resp := aosResp π (r + aosChalPi g H ring m π r sSim * sk) sSim

/-- Concrete valid CDS signature by signer `0` over `ZMod 7`. -/
@[expose] def cdsSig7 : RingSig (ZMod 7) 7 3 :=
  craftRawCDS (3 : ZMod 7) (toyHashCDS 7) ring7 5 0 (sks7 0) 4 cSimZero7 sSimZero7

/-- Concrete valid AOS signature by signer `1` over `ZMod 7`. -/
@[expose] def aosSig7 : CyclicSig 7 3 :=
  craftRawAOS (3 : ZMod 7) (toyHashAOS 7) ring7 5 1 (sks7 1) 4 (sSim7 1)

/-- Cyclic shift `(i + 1) mod 3` on `Fin 3`. -/
@[expose] def cyclicNext3 (i : Fin 3) : Fin 3 :=
  if h : i.val + 1 < 3 then ⟨i.val + 1, h⟩ else ⟨0, Nat.succ_pos 2⟩

/-- Generator of the proper subgroup `⟨(1, 0)⟩` in `ZMod 7 × ZMod 7`. -/
@[expose] def g2d : ZMod 7 × ZMod 7 := (1, 0)

/-- Valid `3`-member ring inside the proper subgroup `⟨(1, 0)⟩ ≤ ZMod 7 × ZMod 7`. -/
@[expose] def ring2dSub : Fin 3 → ZMod 7 × ZMod 7 :=
  ![(2 : ZMod 7) • (1, 0), (4 : ZMod 7) • (1, 0), (5 : ZMod 7) • (1, 0)]

/-- Invalid ring over `ZMod 7 × ZMod 7` whose entry `1` is `(0, 1) ∉ ⟨(1, 0)⟩`. -/
@[expose] def ring2dBad : Fin 3 → ZMod 7 × ZMod 7 :=
  ![(2 : ZMod 7) • (1, 0), (0, 1), (5 : ZMod 7) • (1, 0)]

/-- Invalid ring over `ZMod 7` containing an identity key `0` at index `0`. -/
@[expose] def ringZero7 : Fin 3 → ZMod 7 := ![0, 1, 5]

/-- Invalid ring over `ZMod 7` containing duplicate public keys (`ringDup7 0 = ringDup7 1`). -/
@[expose] def ringDup7 : Fin 3 → ZMod 7 := ![6, 6, 5]

/-- Constant duplicate ring `fun _ => 6` over `ZMod 7` for testing cyclic-rotation domain
separation. -/
@[expose] def ringConst7 : Fin 3 → ZMod 7 := fun _ => 6

/-- Raw AOS signature on constant ring `ringConst7` closing `aosWalk` from index `0`. -/
@[expose] def rawConst7 : CyclicSig 7 3 :=
  craftRawAOS (3 : ZMod 7) (toyHashAOS 7) ringConst7 5 0 2 4 (sSim7 0)

/-- Cyclically rotated candidate signature on constant ring `ringConst7`. -/
@[expose] def rotConst7 : CyclicSig 7 3 :=
  ⟨aosStep (3 : ZMod 7) (toyHashAOS 7) ringConst7 5 0 rawConst7.c0 (rawConst7.resp 0),
    fun i => rawConst7.resp (cyclicNext3 i)⟩

/-- Cyclically rotated candidate signature on valid distinct ring `ring7`. -/
@[expose] def rotValid7 : CyclicSig 7 3 :=
  ⟨aosStep (3 : ZMod 7) (toyHashAOS 7) ring7 5 0 aosSig7.c0 (aosSig7.resp 0),
    fun i => aosSig7.resp (cyclicNext3 i)⟩

/-- Toy algebraic hash over `ZMod 7 × ZMod 7` for CDS ring signatures. -/
@[expose] def toyHashCDS2d (ring : Fin 3 → ZMod 7 × ZMod 7) (m : ZMod 7)
    (commits : Fin 3 → ZMod 7 × ZMod 7) : ZMod 7 :=
  m + ∑ i : Fin 3,
    ((i.val + 1 : ℕ) : ZMod 7) *
      ((match ring i with | (a, b) => a + b) + (match commits i with | (a, b) => a + 2 * b))

/-- Toy position-indexed algebraic chain hash over `ZMod 7 × ZMod 7` for AOS cyclic ring
signatures. -/
@[expose] def toyHashAOS2d (ring : Fin 3 → ZMod 7 × ZMod 7) (m : ZMod 7) (idx : Fin 3)
    (pt : ZMod 7 × ZMod 7) : ZMod 7 :=
  m + ((idx.val + 1 : ℕ) : ZMod 7) * (match pt with | (a, b) => a + 2 * b) +
    ∑ i : Fin 3, ((i.val + 1 : ℕ) : ZMod 7) * (match ring i with | (a, b) => a + b)

/-- Executable `decide` tests over `ZMod 7`, `ZMod 11`, and `ZMod 7 × ZMod 7`: positive
completeness across all three signers of valid distinct non-identity subgroup rings (`ring7`,
`ring11`, and `ring2dSub`), and negative rejection of wrong secret keys, tampered challenges,
tampered responses, and tampered AOS seeds. -/
theorem ringSig_exec_positive_and_tamper_boundaries :
    ValidRing 7 (3 : ZMod 7) ring7 ∧
    ValidRing 11 (2 : ZMod 11) ring11 ∧
    ValidRing 7 g2d ring2dSub ∧
    (∀ π : Fin 3, ∀ r : ZMod 7,
      sign (3 : ZMod 7) (toyHashCDS 7) ring7 5 π (sks7 π) r (cSim7 π) (sSim7 π) =
        some (craftRawCDS (3 : ZMod 7) (toyHashCDS 7) ring7 5 π (sks7 π) r (cSim7 π) (sSim7 π)) ∧
      verify (3 : ZMod 7) (toyHashCDS 7) ring7 5
        (craftRawCDS (3 : ZMod 7) (toyHashCDS 7) ring7 5 π (sks7 π) r (cSim7 π) (sSim7 π))) ∧
    (∀ π : Fin 3, ∀ r : ZMod 7,
      aosSign (3 : ZMod 7) (toyHashAOS 7) ring7 5 π (sks7 π) r (sSim7 π) =
        some (craftRawAOS (3 : ZMod 7) (toyHashAOS 7) ring7 5 π (sks7 π) r (sSim7 π)) ∧
      aosVerify (3 : ZMod 7) (toyHashAOS 7) ring7 5
        (craftRawAOS (3 : ZMod 7) (toyHashAOS 7) ring7 5 π (sks7 π) r (sSim7 π))) ∧
    (∀ π : Fin 3,
      aosSign (2 : ZMod 11) (toyHashAOS 11) ring11 4 π (sks11 π) 6
        (fun j => (Fin.val (Subtype.val j) + 3 : ZMod 11)) =
        some (craftRawAOS (2 : ZMod 11) (toyHashAOS 11) ring11 4 π (sks11 π) 6
          (fun j => (Fin.val (Subtype.val j) + 3 : ZMod 11))) ∧
      aosVerify (2 : ZMod 11) (toyHashAOS 11) ring11 4
        (craftRawAOS (2 : ZMod 11) (toyHashAOS 11) ring11 4 π (sks11 π) 6
          (fun j => (Fin.val (Subtype.val j) + 3 : ZMod 11)))) ∧
    sign g2d toyHashCDS2d ring2dSub 4 0 2 3 cSimZero7 sSimZero7 =
      some (craftRawCDS g2d toyHashCDS2d ring2dSub 4 0 2 3 cSimZero7 sSimZero7) ∧
    verify g2d toyHashCDS2d ring2dSub 4
      (craftRawCDS g2d toyHashCDS2d ring2dSub 4 0 2 3 cSimZero7 sSimZero7) ∧
    aosSign g2d toyHashAOS2d ring2dSub 4 2 5 3 (sSim7 2) =
      some (craftRawAOS g2d toyHashAOS2d ring2dSub 4 2 5 3 (sSim7 2)) ∧
    aosVerify g2d toyHashAOS2d ring2dSub 4
      (craftRawAOS g2d toyHashAOS2d ring2dSub 4 2 5 3 (sSim7 2)) ∧
    sign (3 : ZMod 7) (toyHashCDS 7) ring7 5 0 6 4 cSimZero7 sSimZero7 = none ∧
    aosSign (3 : ZMod 7) (toyHashAOS 7) ring7 5 0 6 4 (sSim7 0) = none ∧
    (verify (3 : ZMod 7) (toyHashCDS 7) ring7 5
        { cdsSig7 with chal := fun i => cdsSig7.chal i + if i = 0 then 1 else 0 } ↔ False) ∧
    (verify (3 : ZMod 7) (toyHashCDS 7) ring7 5
        (craftRawCDS (3 : ZMod 7) (toyHashCDS 7) ring7 5 0 6 4 cSimZero7 sSimZero7) ↔ False) ∧
    (aosVerify (3 : ZMod 7) (toyHashAOS 7) ring7 5
        { aosSig7 with c0 := aosSig7.c0 + 1 } ↔ False) := by
  decide

/-- Executable `decide` regression tests for all five invalid-ring and cyclic-rotation classes:
1. empty rings (`n = 0`),
2. zero generator (`g = 0`),
3. identity ring member (`ring i = 0`),
4. non-subgroup decoy key (`(0, 1) ∉ ⟨(1, 0)⟩`),
5. duplicate ring keys and cyclic-rotation attempts (both `aosVerify` rejection and raw `aosWalk`
   non-closure under position-indexed `aosStep`). -/
theorem ringSig_invalid_ring_and_rotation_rejections :
    -- (1) Empty ring n = 0, (2) zero generator g = 0, and (3) identity member ring i = 0
    (¬ ValidRing 7 (1 : ZMod 7) (Fin.elim0 : Fin 0 → ZMod 7) ∧
      (∀ c0 : ZMod 7,
        ¬ aosVerify (1 : ZMod 7) (fun _ _ i _ => Fin.elim0 i) Fin.elim0 (0 : ZMod 7)
          ⟨c0, Fin.elim0⟩) ∧
      ¬ verify (1 : ZMod 7) (fun _ m _ => m) Fin.elim0 (0 : ZMod 7)
        ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩ ∧
      ¬ ValidRing 7 (0 : ZMod 7) ring7 ∧
      ¬ ValidRing 7 (0 : ZMod 7) (0 : Fin 3 → ZMod 7) ∧
      sign (0 : ZMod 7) (toyHashCDS 7) (0 : Fin 3 → ZMod 7) 5 0 0 4 cSimZero7 sSimZero7 = none ∧
      aosSign (0 : ZMod 7) (toyHashAOS 7) (0 : Fin 3 → ZMod 7) 5 0 0 4 (sSim7 0) = none ∧
      ¬ verify (0 : ZMod 7) (toyHashCDS 7) (0 : Fin 3 → ZMod 7) 5
        (craftRawCDS (0 : ZMod 7) (toyHashCDS 7) 0 5 0 0 4 cSimZero7 sSimZero7) ∧
      ¬ aosVerify (0 : ZMod 7) (toyHashAOS 7) (0 : Fin 3 → ZMod 7) 5
        (craftRawAOS (0 : ZMod 7) (toyHashAOS 7) 0 5 0 0 4 (sSim7 0)) ∧
      ¬ ValidRing 7 (3 : ZMod 7) ringZero7 ∧
      sign (3 : ZMod 7) (toyHashCDS 7) ringZero7 5 0 0 4 cSimZero7 sSimZero7 = none ∧
      aosSign (3 : ZMod 7) (toyHashAOS 7) ringZero7 5 0 0 4 (sSim7 0) = none ∧
      ¬ verify (3 : ZMod 7) (toyHashCDS 7) ringZero7 5
        (craftRawCDS (3 : ZMod 7) (toyHashCDS 7) ringZero7 5 0 0 4 cSimZero7 sSimZero7) ∧
      ¬ aosVerify (3 : ZMod 7) (toyHashAOS 7) ringZero7 5
        (craftRawAOS (3 : ZMod 7) (toyHashAOS 7) ringZero7 5 0 0 4 (sSim7 0))) ∧
    -- (4) Non-subgroup decoy key and (5) duplicate keys + cyclic-rotation rejections
    ((∀ sk : ZMod 7, ring2dBad 1 ≠ sk • g2d) ∧
      ¬ ValidRing 7 g2d ring2dBad ∧
      sign g2d toyHashCDS2d ring2dBad 4 0 2 3 cSimZero7 sSimZero7 = none ∧
      aosSign g2d toyHashAOS2d ring2dBad 4 2 5 3 (sSim7 2) = none ∧
      ¬ verify g2d toyHashCDS2d ring2dBad 4
        (craftRawCDS g2d toyHashCDS2d ring2dBad 4 0 2 3 cSimZero7 sSimZero7) ∧
      ¬ aosVerify g2d toyHashAOS2d ring2dBad 4
        (craftRawAOS g2d toyHashAOS2d ring2dBad 4 2 5 3 (sSim7 2)) ∧
      ¬ ValidRing 7 (3 : ZMod 7) ringDup7 ∧
      ¬ ValidRing 7 (3 : ZMod 7) ringConst7 ∧
      sign (3 : ZMod 7) (toyHashCDS 7) ringDup7 5 0 2 4 cSimZero7 sSimZero7 = none ∧
      aosSign (3 : ZMod 7) (toyHashAOS 7) ringDup7 5 0 2 4 (sSim7 0) = none ∧
      ¬ verify (3 : ZMod 7) (toyHashCDS 7) ringDup7 5
        (craftRawCDS (3 : ZMod 7) (toyHashCDS 7) ringDup7 5 0 2 4 cSimZero7 sSimZero7) ∧
      ¬ aosVerify (3 : ZMod 7) (toyHashAOS 7) ringConst7 5 rawConst7 ∧
      ¬ aosVerify (3 : ZMod 7) (toyHashAOS 7) ringConst7 5 rotConst7 ∧
      ¬ aosVerify (3 : ZMod 7) (toyHashAOS 7) ring7 5 rotValid7 ∧
      aosWalk (3 : ZMod 7) (toyHashAOS 7) ringConst7 5 rawConst7.resp rawConst7.c0
        (List.finRange 3) = rawConst7.c0 ∧
      aosWalk (3 : ZMod 7) (toyHashAOS 7) ringConst7 5 rotConst7.resp rotConst7.c0
        (List.finRange 3) ≠ rotConst7.c0) := by
  exact ⟨by decide, by decide⟩

/-- Distribution, subgroup-commitment, minimal `validRing_iff`, and game-level anonymity checks
exercising the full public theorem surface of `AOSRingSig` and `AOSRingSig.Concrete`. -/
theorem ringSig_distribution_support_and_game_anonymity :
    -- Universal empty-ring n = 0 rejection for all CyclicSig and RingSig
    (∀ (sig : CyclicSig 7 0),
      ¬ aosVerify (1 : ZMod 7) (fun _ _ i _ => Fin.elim0 i) Fin.elim0 (0 : ZMod 7) sig) ∧
    (∀ (sig : RingSig (ZMod 7) 7 0),
      ¬ verify (1 : ZMod 7) (fun _ m _ => m) Fin.elim0 (0 : ZMod 7) sig) ∧
    -- Minimal validRing_iff equivalence
    (ValidRing 7 (3 : ZMod 7) ring7 ↔
      0 < 3 ∧ Function.Injective ring7 ∧
        ∀ i : Fin 3, ring7 i ≠ 0 ∧ ∃ x : ZMod 7, ring7 i = x • (3 : ZMod 7)) ∧
    -- sign_eq_none_iff and aosSign_eq_none_iff
    (sign (3 : ZMod 7) (toyHashCDS 7) ringZero7 5 0 0 4 cSimZero7 sSimZero7 = none) ∧
    (aosSign (3 : ZMod 7) (toyHashAOS 7) ringZero7 5 0 0 4 (sSim7 0) = none) ∧
    -- Completeness theorems verify_sign and aosVerify_aosSign
    (∃ sig, sign (3 : ZMod 7) (toyHashCDS 7) ring7 5 0 (sks7 0) 4 cSimZero7 sSimZero7 = some sig ∧
      verify (3 : ZMod 7) (toyHashCDS 7) ring7 5 sig) ∧
    (∃ sig, aosSign (3 : ZMod 7) (toyHashAOS 7) ring7 5 1 (sks7 1) 4 (sSim7 1) = some sig ∧
      aosVerify (3 : ZMod 7) (toyHashAOS 7) ring7 5 sig) ∧
    -- Distribution abort on invalid rings (0-key, non-subgroup decoy, duplicate key, g = 0)
    signDist (3 : ZMod 7) (toyHashCDS 7) ringZero7 5 0 0 = PMF.pure none ∧
    signDist g2d toyHashCDS2d ring2dBad 4 0 2 = PMF.pure none ∧
    signDist (3 : ZMod 7) (toyHashCDS 7) ringDup7 5 0 2 = PMF.pure none ∧
    signDist (0 : ZMod 7) (toyHashCDS 7) (0 : Fin 3 → ZMod 7) 5 0 0 = PMF.pure none ∧
    aosSignDist (3 : ZMod 7) (toyHashAOS 7) ringZero7 5 0 0 = PMF.pure none ∧
    aosSignDist g2d toyHashAOS2d ring2dBad 4 2 5 = PMF.pure none ∧
    aosSignDist (0 : ZMod 7) (toyHashAOS 7) (0 : Fin 3 → ZMod 7) 5 0 0 = PMF.pure none ∧
    -- Support soundness & subgroup commitment invariance on proper-subgroup ring2dSub
    (∀ sig : RingSig (ZMod 7 × ZMod 7) 7 3,
      some sig ∈ (signDist g2d toyHashCDS2d ring2dSub 4 0 2).support →
      verify g2d toyHashCDS2d ring2dSub 4 sig ∧
        ∀ i : Fin 3, ∃ u : ZMod 7, sig.commit i = u • g2d) ∧
    (∀ sig : CyclicSig 7 3,
      some sig ∈ (aosSignDist g2d toyHashAOS2d ring2dSub 4 2 5).support →
      aosVerify g2d toyHashAOS2d ring2dSub 4 sig) ∧
    -- Exact PMF signer ambiguity on valid ring2dSub
    signDist g2d toyHashCDS2d ring2dSub 4 0 2 = signDist g2d toyHashCDS2d ring2dSub 4 2 5 ∧
    aosSignDist g2d toyHashAOS2d ring2dSub 4 0 2 = aosSignDist g2d toyHashAOS2d ring2dSub 4 2 5 ∧
    -- Game-level IndistinguishableWithin packaging
    Game.IndistinguishableWithin
      (cdsAnonymityGame (fun _ => (3 : ZMod 7)) (fun _ => toyHashCDS 7) (fun _ => ring7)
        (fun _ => sks7) (fun (_ : Unit) _ => PMF.pure ((), (5 : ZMod 7), (0 : Fin 3), (1 : Fin 3)))
        (fun _ _ _ _ => PMF.pure true) false)
      (cdsAnonymityGame (fun _ => (3 : ZMod 7)) (fun _ => toyHashCDS 7) (fun _ => ring7)
        (fun _ => sks7) (fun (_ : Unit) _ => PMF.pure ((), (5 : ZMod 7), (0 : Fin 3), (1 : Fin 3)))
        (fun _ _ _ _ => PMF.pure true) true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (aosAnonymityGame (fun _ => (3 : ZMod 7)) (fun _ => toyHashAOS 7) (fun _ => ring7)
        (fun _ => sks7) (fun (_ : Unit) _ => PMF.pure ((), (5 : ZMod 7), (0 : Fin 3), (1 : Fin 3)))
        (fun _ _ _ _ => PMF.pure true) false)
      (aosAnonymityGame (fun _ => (3 : ZMod 7)) (fun _ => toyHashAOS 7) (fun _ => ring7)
        (fun _ => sks7) (fun (_ : Unit) _ => PMF.pure ((), (5 : ZMod 7), (0 : Fin 3), (1 : Fin 3)))
        (fun _ _ _ _ => PMF.pure true) true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hv7 : ValidRing 7 (3 : ZMod 7) ring7 := by decide
  refine ⟨fun _ ⟨⟨hn, _⟩, _⟩ => Nat.not_lt_zero 0 hn,
    fun _ ⟨⟨hn, _⟩, _⟩ => Nat.not_lt_zero 0 hn,
    validRing_iff 7 (3 : ZMod 7) ring7,
    (sign_eq_none_iff (3 : ZMod 7) (toyHashCDS 7) ringZero7 5 0 0 4 cSimZero7 sSimZero7).mpr
      (by decide),
    (aosSign_eq_none_iff (3 : ZMod 7) (toyHashAOS 7) ringZero7 5 0 0 4 (sSim7 0)).mpr
      (by decide),
    verify_sign (3 : ZMod 7) (toyHashCDS 7) ring7 5 0 hv7 rfl 4 cSimZero7 sSimZero7,
    aosVerify_aosSign (3 : ZMod 7) (toyHashAOS 7) ring7 5 1 hv7 rfl 4 (sSim7 1),
    (signDist_eq_pure_none_iff (3 : ZMod 7) (toyHashCDS 7) ringZero7 5 0 0).mpr (by decide),
    (signDist_eq_pure_none_iff g2d toyHashCDS2d ring2dBad 4 0 2).mpr (by decide),
    (signDist_eq_pure_none_iff (3 : ZMod 7) (toyHashCDS 7) ringDup7 5 0 2).mpr (by decide),
    (signDist_eq_pure_none_iff (0 : ZMod 7) (toyHashCDS 7) 0 5 0 0).mpr (by decide),
    (aosSignDist_eq_pure_none_iff (3 : ZMod 7) (toyHashAOS 7) ringZero7 5 0 0).mpr (by decide),
    (aosSignDist_eq_pure_none_iff g2d toyHashAOS2d ring2dBad 4 2 5).mpr (by decide),
    (aosSignDist_eq_pure_none_iff (0 : ZMod 7) (toyHashAOS 7) 0 5 0 0).mpr (by decide),
    fun _ h => verify_of_mem_support_signDist g2d toyHashCDS2d ring2dSub 4 0 2 h,
    fun _ h => aosVerify_of_mem_support_aosSignDist g2d toyHashAOS2d ring2dSub 4 2 5 h,
    signDist_eq g2d toyHashCDS2d ring2dSub 4 0 2 (by decide) (by decide),
    aosSignDist_eq g2d toyHashAOS2d ring2dSub 4 0 2 (by decide) (by decide),
    cdsAnonymity_indistinguishableWithin _ _ _ _ _ _ _,
    aosAnonymity_indistinguishableWithin _ _ _ _ _ _ _⟩

end CslibFrontierTests.Crypto.AOSRingSig
