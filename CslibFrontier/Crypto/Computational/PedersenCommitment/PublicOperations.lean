/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.PublicOperations
public import CslibFrontier.Crypto.Computational.PedersenCommitment
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Public-operation certificates for Pedersen commitments

`PrimeOrderGroupFamily.pedersenPublicOperations` certifies deterministic commitment evaluation
on supplied randomness and verification using exactly the public key bytes of `pedersenScheme`.
It reuses `encodePedersenCommit`, `validPedersenMessageBool`, the encoded verifier
`encodePedersenVerify`, and their polynomial-time certificates from
`CslibFrontier.Crypto.Computational.PedersenCommitment`. Deterministic commitment evaluation
gates on `validPedersenMessageBool` (returning `([], [])` on invalid or non-canonical messages),
and the randomness law at security parameter `n` is the canonical binary encoding of a nonzero
`sampleNonzeroExp n` draw; the exact map equation recovers `pedersenScheme.commitDist n`
(`pedersenCommitProb` unwrapped via `Option.getD · ([], [])`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenPublicOperations`: efficient public deterministic
  operations matching the fair-coin randomness law of `pedersenScheme`.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM

variable (F : PrimeOrderGroupFamily)

/-- Deterministic Pedersen commitment evaluation and verification from `pedersenScheme.encodeKey`,
gating `commit` on `F.validPedersenMessageBool k.desc m` (returning `([], [])` on invalid messages),
with randomness law given by the canonical bits of `F.sampleNonzeroExp n k.desc`. -/
noncomputable def pedersenPublicOperations : F.pedersenScheme.PublicOperations where
  commit k m coins :=
    if F.validPedersenMessageBool k.desc m then
      (F.encodePedersenCommit (k.desc, F.encode k.desc k.element, ofBits m, ofBits coins), coins)
    else
      ([], [])
  randomness n k := (ProbComp.eval (F.sampleNonzeroExp n k.desc)).map Nat.bits
  map_commit n k m := by
    simp only [pedersenScheme, pedersenCommitProb]
    split_ifs with hv
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, ofBits_bits, Option.getD_some]
    · simp only [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def, Option.getD_none,
        PMF.bind_const]
  commit_polyTime := by
    dsimp only [pedersenScheme]
    have hcommit := F.computableInPolyTime_encodePedersenCommit
    fun_prop
  verify_polyTime := by
    have hv : ComputableInPolyTime
        (fun p : F.PedersenKey × List Bool × List Bool × List Bool =>
          F.encodePedersenVerify ((p.1.desc, F.encode p.1.desc p.1.element), p.2))
        (encProd F.pedersenScheme.encodeKey
          (encProd encBits (encProd encBits encBits))) encBool := by
      dsimp only [pedersenScheme]
      have hverify := F.computableInPolyTime_encodePedersenVerify
      fun_prop
    convert hv using 1
    funext ⟨⟨d, h⟩, m, c, o⟩
    exact (F.encodePedersenVerify_encode d h m c o).symm

end Cslib.Crypto.PrimeOrderGroupFamily
