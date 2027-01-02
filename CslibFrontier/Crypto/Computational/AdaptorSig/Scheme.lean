/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Computational.SchnorrSignature.NativeROM
public import CslibFrontier.Crypto.Protocols.AdaptorSig
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational word-level Schnorr adaptor signatures

This module defines word-level Schnorr adaptor pre-signing, pre-verification, adaptation, and
witness extraction over an arbitrary `PrimeOrderGroupFamily`, certifies uniform strict-PPT and
polynomial-time bounds for all four algorithms, and proves their operational equivalence and
marginal unlinkability against `Cslib.Crypto.Protocols.AdaptorSig` and
`Cslib.Crypto.PrimeOrderGroupFamily.schnorrROMSign` / `schnorrROMVerify`.

* Pre-signing `schnorrPreSign` rejects the identity statement `F.encode d 0` (returning `pure []`),
  otherwise draws a fair-coin nonzero commitment exponent `r ← sampleNonzeroExp n d`, maps it
  modulo `F.order d`, shifts the hashed commitment word by the statement word via
  `F.add (d, R, stmt)`, queries the `m`-bit random oracle at `(msg, F.add (d, R, stmt))`, and
  outputs `encProd encBits encBits (R, schnorrRespondBits (d, sk, nonce, c))`.
* Pre-verification `schnorrPreVerify` enforces canonical pair framing on `preSig` and rejects the
  identity statement `F.encode d 0`, then queries the shifted commitment
  `(msg, F.add (d, R, stmt))` and checks `schnorrSigVerifyBits (d, pk, msg, (R, sHat), c)`.
* Adaptation `schnorrAdapt` enforces canonical pair framing on `preSig` and canonical nonzero
  scalar validation (`F.isScalarWord d wit && wit != []`), adding `t • g` and `t mod q` to the
  decoded pre-signature and returning `[]` on invalid inputs.
* Extraction `schnorrExtractWit` enforces canonical pair framing on both `preSig` and `sig`,
  nonzero scalar difference `w = (s - sHat) mod F.order d`, and commitment binding
  `F.add (d, R, w • g) = R'`, returning `some w.bits` on valid adapted pairs (including
  non-canonical response scalars) and `none` otherwise.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrPreSign`: native word-level pre-signing.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrPreVerify`: native word-level pre-verification.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrAdapt`: deterministic polynomial-time adaptation.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrExtractWit`: deterministic polynomial-time witness
  extraction.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_schnorrPreSign`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_schnorrPreVerify`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_schnorrAdapt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_schnorrExtractWit`: uniform strict-PPT
  and polynomial-time certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.preVerify_schnorrPreSign_roOracle`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrROMVerify_schnorrAdapt_of_preVerify`: pre-signature
  correctness and adaptor completeness under the shared random oracle.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrExtractWit_eq_some_of_verify`: commitment-bound
  witness extraction soundness bridging directly to
  `Cslib.Crypto.Protocols.AdaptorSig.extract_eq_of_verify`.
* `Cslib.Crypto.PrimeOrderGroupFamily.atomicSwap_extract_and_adapt_roOracle`: cross-chain
  atomic-swap witness extraction and re-adaptation across two matching-order group families.
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_schnorrAdapt_schnorrROMSign`:
  `(F.order d)⁻¹ + 2 / 2 ^ n` marginal unlinkability under any stateful `m`-bit hash oracle,
  mirroring `AdaptorSig.preSignAdaptProb_eq_schnorrSignProb`.

## References

This module formalizes an unregistered step; the adaptor-signature papers below are cited for
background context and are not yet registered in `references.bib`.

* L. Aumayr, O. Ersoy, A. Erwig, S. Faust, K. Hostáková, M. Maffei, P. Moreno-Sanchez, and
  S. Riahi, *Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures*,
  EUROCRYPT 2021.
* A. Poelstra, *Adaptor Signatures and Atomic Swaps from Scriptless Scripts*, 2017.
* [C.-P. Schnorr, *Efficient Signature Generation by Smart Cards*][Schnorr1991].
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.AdaptorSig Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Word-level adaptor algorithms and efficiency certificates -/

/-- Native word-level Schnorr adaptor pre-signing: reject the degenerate identity statement
`F.encode d 0` (computed as `F.smul (d, 0, F.encode d (F.generator d))`, returning `pure []`),
otherwise draw a fair-coin nonzero exponent `r ← sampleNonzeroExp n d`, normalize modulo
`F.order d`, hash `(msg, F.add (d, r • g, stmt))` truncated to `m` bits, and compute the
pre-signature `(r • g, r + c * sk)`. -/
noncomputable def schnorrPreSign (n : ℕ) (d : F.Desc) (m : ℕ) (sk stmt msg : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if stmt == F.smul (d, 0, F.encode d (F.generator d)) then
    pure []
  else do
    let r ← ProbOracleComp.sample (F.sampleNonzeroExp n d)
    let nonce := (r % F.order d).bits
    let rPoint := F.schnorrCommitBits (d, nonce)
    let rPlusT := F.add (d, rPoint, stmt)
    let c ← List.take m <$> ProbOracleComp.query ((), encProd encBits encBits (msg, rPlusT))
    return encProd encBits encBits (rPoint, F.schnorrRespondBits (d, sk, nonce, c))

/-- Native word-level Schnorr adaptor pre-verification: decode `(R, sHat)`, enforce canonical pair
framing and reject the identity statement `F.encode d 0`, then hash `(msg, F.add (d, R, stmt))`
truncated to `m` bits and check `schnorrSigVerifyBits`. -/
def schnorrPreVerify (d : F.Desc) (m : ℕ) (pk stmt msg preSig : List Bool) :
    FunctionOracleComp Unit Bool := do
  let rs := (Decoder.bits.pair Decoder.bits).decode preSig
  if encProd encBits encBits rs == preSig &&
      stmt != F.smul (d, 0, F.encode d (F.generator d)) then
    let rPlusT := F.add (d, rs.1, stmt)
    let c ← List.take m <$> ProbOracleComp.query ((), encProd encBits encBits (msg, rPlusT))
    return F.schnorrSigVerifyBits (d, pk, msg, rs, c)
  else
    return false

/-- Deterministic word-level adaptation: decode pre-signature `(R, sHat)`, enforce canonical pair
framing on `preSig` and canonical nonzero scalar validation on `wit`
(`F.isScalarWord d wit && wit != []`), and add `wit • g` and `wit mod F.order d` to obtain
`(R + wit • g, (sHat + wit) mod F.order d)`, returning `[]` on invalid inputs. -/
def schnorrAdapt (d : F.Desc) (preSig wit : List Bool) : List Bool :=
  let rs := (Decoder.bits.pair Decoder.bits).decode preSig
  if encProd encBits encBits rs == preSig && F.isScalarWord d wit && wit != [] then
    encProd encBits encBits
      (F.add (d, rs.1, F.schnorrCommitBits (d, wit)),
        ((ofBits rs.2 + ofBits wit) % F.order d).bits)
  else
    []

/-- Deterministic commitment-bound word-level witness extraction: decode pre-signature `(R, sHat)`
and adapted signature `(R', s)`, compute `w = (s - sHat) mod F.order d`, enforce canonical pair
framing on both inputs, nonzero witness `w ≠ 0`, and commitment binding
`F.add (d, R, w • g) = R'`, returning `some w.bits` on success and `none` otherwise. -/
def schnorrExtractWit (d : F.Desc) (preSig sig : List Bool) : Option (List Bool) :=
  let rs := (Decoder.bits.pair Decoder.bits).decode preSig
  let tz := (Decoder.bits.pair Decoder.bits).decode sig
  let w := (ofBits tz.2 + (F.order d - ofBits rs.2 % F.order d)) % F.order d
  if encProd encBits encBits rs == preSig && encProd encBits encBits tz == sig &&
      w != 0 && F.add (d, rs.1, F.schnorrCommitBits (d, w.bits)) == tz.1 then
    some w.bits
  else
    none

/-- Pre-signing is uniformly strict oracle-PPT in the unary security parameter, description,
unary challenge width, secret key, statement word, and message. -/
theorem isOraclePPTOn_schnorrPreSign :
    IsOraclePPTOn
      (encProd encUnary
        (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits)))))
      encBits
      (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.schnorrPreSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  ppt [PrimeOrderGroupFamily.schnorrPreSign]

/-- Pre-verification is uniformly strict oracle-PPT in the description, unary challenge width,
public key, statement word, message, and pre-signature word. -/
theorem isOraclePPTOn_schnorrPreVerify :
    IsOraclePPTOn
      (encProd F.encDesc
        (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))))
      encBool
      (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool × List Bool =>
        F.schnorrPreVerify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have _ := hdec.encoding_comp
  ppt [PrimeOrderGroupFamily.schnorrPreVerify]

/-- Deterministic adaptation is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_schnorrAdapt :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.schnorrAdapt p.1 p.2.1 p.2.2)
      (encDescBitsPair F.encDesc) encBits := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have _ := hdec.encoding_comp
  polytime [PrimeOrderGroupFamily.schnorrAdapt]

/-- Deterministic commitment-bound witness extraction is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_schnorrExtractWit :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.schnorrExtractWit p.1 p.2.1 p.2.2)
      (encDescBitsPair F.encDesc) (encSilentOption encBits) := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have _ := hdec.encoding_comp
  have hw : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool =>
        (ofBits ((Decoder.bits.pair Decoder.bits).decode p.2.2).2 +
          (F.order p.1 - ofBits ((Decoder.bits.pair Decoder.bits).decode p.2.1).2 % F.order p.1)) %
          F.order p.1)
      (encDescBitsPair F.encDesc) encNat := by
    refine ComputableInPolyTime.binary_mod' ?_ (by polytime)
    refine ComputableInPolyTime.binary_add' (by polytime) ?_
    exact ComputableInPolyTime.binary_sub' (by polytime)
      (ComputableInPolyTime.binary_mod' (by polytime) (by polytime))
  polytime [PrimeOrderGroupFamily.schnorrExtractWit]

/-! ### Algebraic realizations and bridges to `AdaptorSig` -/

private theorem smul_zero_encode_generator (d : F.Desc) :
    F.smul (d, 0, F.encode d (F.generator d)) = F.encode d 0 := by
  rw [F.smul_encode, Nat.cast_zero, zero_smul]

private theorem encScalar_ne_nil_of_ne_zero (d : F.Desc) {t : ZMod (F.order d)} (ht : t ≠ 0) :
    F.encScalar d t ≠ [] := by
  intro h
  exact ht ((ZMod.val_eq_zero t).mp (Nat.bits_eq_nil.mp h))

/-- On canonical encoded pre-signatures and nonzero scalar witnesses `t ≠ 0`, `schnorrAdapt`
realizes `AdaptorSig.adapt`. -/
theorem schnorrAdapt_encScalar (d : F.Desc)
    (ps : PreSig (F.Carrier d) (F.order d)) {t : ZMod (F.order d)} (ht : t ≠ 0) :
    F.schnorrAdapt d (encProd encBits encBits (F.encode d ps.R, F.encScalar d ps.sHat))
      (F.encScalar d t) =
      encProd encBits encBits
        (F.encode d (AdaptorSig.adapt (F.generator d) ps t).R,
          F.encScalar d (AdaptorSig.adapt (F.generator d) ps t).s) := by
  have hne : (F.encScalar d t != []) = true := bne_iff_ne.mpr (F.encScalar_ne_nil_of_ne_zero d ht)
  simp only [schnorrAdapt, Decoder.decode_enc, beq_self_eq_true, F.isScalarWord_encScalar, hne,
    Bool.and_self, ↓reduceIte, schnorrCommitBits_encScalar, F.add_encode, AdaptorSig.adapt]
  simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
  congr 2
  rw [← ZMod.val_natCast (F.order d), Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

/-- On canonically framed pre-signatures and canonical nonzero scalar witnesses, `schnorrAdapt`
places `F.add (d, rs.1, commit wit)` in the first component and `(sHat + wit) mod q` in the
second component. -/
@[simp] theorem decode_schnorrAdapt (d : F.Desc) (preSig wit : List Bool)
    (hpre : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode preSig) = preSig)
    (hwit : F.isScalarWord d wit = true) (hne : wit ≠ []) :
    (Decoder.bits.pair Decoder.bits).decode (F.schnorrAdapt d preSig wit) =
      (F.add (d, ((Decoder.bits.pair Decoder.bits).decode preSig).1,
          F.schnorrCommitBits (d, wit)),
        ((ofBits ((Decoder.bits.pair Decoder.bits).decode preSig).2 + ofBits wit) %
          F.order d).bits) := by
  have hne' : (wit != []) = true := bne_iff_ne.mpr hne
  simp only [schnorrAdapt, hpre, beq_self_eq_true, hwit, hne', Bool.and_self, ↓reduceIte,
    Decoder.decode_enc]

/-- Joint law of `schnorrPreSign` under any stateful `m`-bit hash oracle for any non-identity
statement `T ≠ 0`, expressing the sampled nonzero exponent modulo `F.order d` and matching
`AdaptorSig.preSign` on canonical inputs. -/
theorem runWith_schnorrPreSign (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x : ZMod (F.order d)) {T : F.Carrier d} (hT : T ≠ 0) (msg : List Bool) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.schnorrPreSign n d m (F.encScalar d x) (F.encode d T) msg) state =
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind
        fun r =>
          (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d + T))) state).map
            fun (c, st') =>
              let ps := preSign (F.generator d)
                (fun _ _ _ => (ofBits (List.ofFn c) : ZMod (F.order d))) x msg T r
              (encProd encBits encBits (F.encode d ps.R, F.encScalar d ps.sHat), st') := by
  unfold schnorrPreSign
  simp only [F.smul_zero_encode_generator d, beq_false_of_ne ((F.encode_injective d).ne hT),
    Bool.false_eq_true, ↓reduceIte]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_map]
  congr 1 with r : 1
  have hnonce : (r % F.order d).bits = F.encScalar d (r : ZMod (F.order d)) := by
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast]
  simp only [Function.comp_def, hnonce, schnorrCommitBits_encScalar, F.add_encode,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun ⟨c, st'⟩ => ?_)
  have hc : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
  simp only [Function.comp_apply, hc, schnorrRespondBits_encScalar, preSign, Prod.map_apply,
    id_eq]

/-- Joint law of `schnorrPreVerify` under any stateful `m`-bit hash oracle: enforces canonical pair
framing on `preSig` and non-identity statement `stmt ≠ F.encode d 0`, failing closed to
`PMF.pure (false, state)` otherwise. -/
theorem runWith_schnorrPreVerify (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (pk stmt msg preSig : List Bool) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.schnorrPreVerify d m pk stmt msg preSig) state =
      let rs := (Decoder.bits.pair Decoder.bits).decode preSig
      if encProd encBits encBits rs = preSig ∧ stmt ≠ F.encode d 0 then
        (reply (encProd encBits encBits (msg, F.add (d, rs.1, stmt))) state).map fun (c, st') =>
          (F.schnorrSigVerifyBits (d, pk, msg, rs, List.ofFn c), st')
      else
        PMF.pure (false, state) := by
  unfold schnorrPreVerify
  dsimp only
  rw [F.smul_zero_encode_generator d]
  by_cases hcond :
      encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode preSig) = preSig ∧
        stmt ≠ F.encode d 0
  · have hb1 : (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode preSig) ==
        preSig) = true := beq_iff_eq.mpr hcond.1
    have hb2 : (stmt != F.encode d 0) = true := bne_iff_ne.mpr hcond.2
    rw [hb1, hb2]
    simp only [hcond.1, hcond.2, ne_eq, not_false_eq_true, and_self, Bool.and_self, ↓reduceIte,
      Function.comp_def, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_comp]
    refine congrArg (PMF.bind _) (funext fun ⟨c, st'⟩ => ?_)
    have hc : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
    simp only [Function.comp_apply, hc, Prod.map_apply, id_eq]
  · have hb : ((encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode preSig) == preSig)
        && (stmt != F.encode d 0)) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ht
      exact hcond ht
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hcond, ProbOracleComp.runWith_pure]

/-- Shared `m`-bit random-oracle reply handler lifting `ROMSignature.oracle (BitString m)` to
`FunctionOracleComp Unit` queries. -/
noncomputable def roWordReply (m : ℕ) :
    Unit × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool) :=
  fun q st => (oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)

/-- **Pre-signature correctness**: under the shared lazy random oracle `oracle (BitString m)`,
every pre-signature generated by `schnorrPreSign` for any non-identity statement
`stmt ≠ F.encode d 0` is accepted by `schnorrPreVerify` with probability `1`. -/
theorem preVerify_schnorrPreSign_roOracle (n : ℕ) (d : F.Desc) (m : ℕ)
    (x : ZMod (F.order d)) {stmt : List Bool} (hstmt : stmt ≠ F.encode d 0)
    (msg : List Bool) (cache : List (List Bool × BitString m))
    (res : Bool × List (List Bool × BitString m))
    (hres : res ∈ (ProbOracleComp.runWith (roWordReply m)
      (do
        let ps ← F.schnorrPreSign n d m (F.encScalar d x) stmt msg
        F.schnorrPreVerify d m (F.encode d (x • F.generator d)) stmt msg ps) cache).support) :
    res.1 = true := by
  supp_cases hres [ProbOracleComp.runWith_bind] with ⟨⟨ps, cache₁⟩, hps, hv⟩
  simp only [schnorrPreSign, F.smul_zero_encode_generator d, beq_false_of_ne hstmt,
    Bool.false_eq_true, ↓reduceIte] at hps
  supp_cases hps [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    roWordReply, PMF.bind_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] with
    ⟨r, -, ⟨c, cSt⟩, hc, rfl, hcache⟩
  dsimp only [oracle] at hc
  have hc_lookup :=
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc).1
  rw [hcache] at hv
  unfold roWordReply at hv
  rw [runWith_schnorrPreVerify] at hv
  simp only [Decoder.decode_enc, hstmt, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hv
  change res ∈ (((oracle (BitString m) _).run cSt).map _).support at hv
  rw [run_oracle_of_lookup_eq_some hc_lookup, PMF.mem_support_map_iff] at hv
  obtain ⟨⟨c', cSt'⟩, hc', rfl⟩ := hv
  rw [PMF.mem_support_pure_iff] at hc'
  rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
  dsimp only
  have hc_take : (List.ofFn c').take m = List.ofFn c' := List.take_of_length_le (by simp)
  have hnonce : (r % F.order d).bits = F.encScalar d (r : ZMod (F.order d)) := by
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast]
  rw [hc_take, hnonce, schnorrCommitBits_encScalar, schnorrRespondBits_encScalar,
    schnorrSigVerifyBits_encode]
  simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
    ZMod.natCast_zmod_val, add_smul, mul_smul, decide_true]

/-- Algebraic verification transfer on words: if a canonically framed pre-signature word `ps`
verifies against canonical public key `F.encode d u` under challenge word `c`, then adapting `ps`
by a nonzero scalar `F.encScalar d t` (`t ≠ 0`) yields a signature word that verifies under the
same `(u, msg, c)`. -/
theorem schnorrSigVerifyBits_schnorrAdapt_of_preVerify (d : F.Desc) (u : F.Carrier d)
    {t : ZMod (F.order d)} (ht : t ≠ 0) (msg ps c : List Bool)
    (hpreCanon : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode ps) = ps)
    (hpre : F.schnorrSigVerifyBits (d, F.encode d u, msg,
      (Decoder.bits.pair Decoder.bits).decode ps, c) = true) :
    F.schnorrSigVerifyBits (d, F.encode d u, msg,
      (Decoder.bits.pair Decoder.bits).decode (F.schnorrAdapt d ps (F.encScalar d t)), c) =
      true := by
  obtain ⟨R, hR⟩ := F.schnorrSigVerifyBits_commitment_mem_range d u msg
    ((Decoder.bits.pair Decoder.bits).decode ps).1
    ((Decoder.bits.pair Decoder.bits).decode ps).2 c hpre
  set rs := (Decoder.bits.pair Decoder.bits).decode ps
  have hpair : rs = (F.encode d R, rs.2) := Prod.ext hR.symm rfl
  rw [hpair, schnorrSigVerifyBits_encode, decide_eq_true_iff] at hpre
  have hsig := verify_adapt_of_preVerify
    (H := fun _ _ _ => (ofBits c : ZMod (F.order d))) (m := msg) (t := t)
    (ps := ⟨R, (ofBits rs.2 : ZMod (F.order d))⟩) hpre
  simp only [verify, AdaptorSig.adapt] at hsig
  rw [F.decode_schnorrAdapt d ps (F.encScalar d t) hpreCanon (F.isScalarWord_encScalar d t)
    (F.encScalar_ne_nil_of_ne_zero d ht), ← hR, schnorrCommitBits_encScalar, F.add_encode,
    schnorrSigVerifyBits_encode]
  simpa only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
    ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, decide_eq_true_iff] using hsig

/-- **Adaptor completeness under `ROMSignature.oracle`**: whenever `schnorrPreVerify` accepts a
pre-signature word `ps` under canonical `pk = F.encode d u` and `stmt = F.encode d (t • g)` and
leaves cache `cache'`, `schnorrROMVerify` accepts `schnorrAdapt d ps (F.encScalar d t)`
deterministically at `cache'`. -/
theorem schnorrROMVerify_schnorrAdapt_of_preVerify (d : F.Desc) (m : ℕ) (u : F.Carrier d)
    (t : ZMod (F.order d)) (msg ps : List Bool)
    (cache cache' : List (List Bool × BitString m))
    (hpre : (true, cache') ∈ (ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d u) (F.encode d (t • F.generator d)) msg ps)
      cache).support) :
    ProbOracleComp.runWith (roWordReply m)
      (F.schnorrROMVerify d m (F.encode d u) msg (F.schnorrAdapt d ps (F.encScalar d t)))
      cache' = PMF.pure (true, cache') := by
  unfold roWordReply at hpre
  rw [runWith_schnorrPreVerify] at hpre
  dsimp only at hpre
  split_ifs at hpre with hcond
  · rcases hcond with ⟨hpreCanon, hstmtNe⟩
    have ht : t ≠ 0 := fun h0 => hstmtNe (by rw [h0, zero_smul])
    simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hpre
    obtain ⟨⟨c, cSt⟩, hc, htrue, rfl⟩ := hpre
    dsimp only [oracle] at hc
    have hc_lookup :=
      (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc).1
    rw [schnorrROMVerify]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, roWordReply, PMF.map_comp,
      PMF.bind_map]
    have hq : ((Decoder.bits.pair Decoder.bits).decode
        (F.schnorrAdapt d ps (F.encScalar d t))).1 =
        F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
          F.encode d (t • F.generator d)) := by
      rw [F.decode_schnorrAdapt d ps (F.encScalar d t) hpreCanon (F.isScalarWord_encScalar d t)
        (F.encScalar_ne_nil_of_ne_zero d ht), schnorrCommitBits_encScalar]
    rw [hq]
    change ((oracle (BitString m) _).run cSt).bind _ = _
    rw [run_oracle_of_lookup_eq_some hc_lookup, PMF.pure_bind]
    have hc_take : (List.ofFn c).take m = List.ofFn c := List.take_of_length_le (by simp)
    simp only [Function.comp_def, hc_take, Prod.map_apply, id_eq,
      F.schnorrSigVerifyBits_schnorrAdapt_of_preVerify d u ht msg ps (List.ofFn c) hpreCanon htrue]
  · simp at hpre

/-- **Commitment-bound witness extraction soundness under `ROMSignature.oracle`**: for any
canonical public key `F.encode d u` and challenge statement `F.encode d (t • g)`, any valid
pre-signature `ps` and canonically framed valid adapted signature `sig` whose decoded commitment
equals `F.add (d, ps.R, stmt)` extract `some (F.encScalar d t)` via `schnorrExtractWit`. -/
theorem schnorrExtractWit_eq_some_of_verify (d : F.Desc) (m : ℕ) (u : F.Carrier d)
    (t : ZMod (F.order d)) (msg ps sig : List Bool)
    (cache cache₁ cache₂ : List (List Bool × BitString m))
    (hpre : (true, cache₁) ∈ (ProbOracleComp.runWith (roWordReply m)
      (F.schnorrPreVerify d m (F.encode d u) (F.encode d (t • F.generator d)) msg ps)
      cache).support)
    (hsig : (true, cache₂) ∈ (ProbOracleComp.runWith (roWordReply m)
      (F.schnorrROMVerify d m (F.encode d u) msg sig) cache₁).support)
    (hsigCanon : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode sig) = sig)
    (hR : ((Decoder.bits.pair Decoder.bits).decode sig).1 =
      F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
        F.encode d (t • F.generator d))) :
    F.schnorrExtractWit d ps sig = some (F.encScalar d t) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  unfold roWordReply at hpre
  rw [runWith_schnorrPreVerify] at hpre
  dsimp only at hpre
  split_ifs at hpre with hcond
  · rcases hcond with ⟨hpreCanon, hstmtNe⟩
    have ht : t ≠ 0 := fun h0 => hstmtNe (by rw [h0, zero_smul])
    simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hpre
    obtain ⟨⟨c₁, cSt₁⟩, hc₁, hv₁, rfl⟩ := hpre
    dsimp only [oracle] at hc₁
    have hc₁_lookup :=
      (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc₁).1
    supp_cases hsig [schnorrROMVerify, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, roWordReply, PMF.bind_map,
      Function.comp_def, Prod.map_apply, id_eq] with ⟨⟨c₂, cSt₂⟩, hc₂, hv₂, rfl⟩
    rw [hR] at hc₂
    change (c₂, cache₂) ∈ ((oracle (BitString m) _).run cSt₁).support at hc₂
    rw [run_oracle_of_lookup_eq_some hc₁_lookup, PMF.mem_support_pure_iff] at hc₂
    rcases Prod.mk.inj hc₂ with ⟨rfl, rfl⟩
    have hv₂ : F.schnorrSigVerifyBits (d, F.encode d u, msg,
        (Decoder.bits.pair Decoder.bits).decode sig, List.ofFn c₂) = true := by
      simpa [List.take_of_length_le (show (List.ofFn c₂).length ≤ m by simp)] using hv₂.symm
    obtain ⟨Rps, hRps⟩ := F.schnorrSigVerifyBits_commitment_mem_range d u msg _ _ _ hv₁
    obtain ⟨Rsig, hRsig⟩ := F.schnorrSigVerifyBits_commitment_mem_range d u msg _ _ _ hv₂
    have hpsPair : (Decoder.bits.pair Decoder.bits).decode ps =
        (F.encode d Rps, ((Decoder.bits.pair Decoder.bits).decode ps).2) := Prod.ext hRps.symm rfl
    have hsigPair : (Decoder.bits.pair Decoder.bits).decode sig =
        (F.encode d Rsig, ((Decoder.bits.pair Decoder.bits).decode sig).2) :=
      Prod.ext hRsig.symm rfl
    have hR_carrier : Rsig = Rps + t • F.generator d := F.encode_injective d <| by
      calc F.encode d Rsig = ((Decoder.bits.pair Decoder.bits).decode sig).1 := hRsig
        _ = F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
              F.encode d (t • F.generator d)) := hR
        _ = F.add (d, F.encode d Rps, F.encode d (t • F.generator d)) := by
              rw [congrArg Prod.fst hpsPair]
        _ = F.encode d (Rps + t • F.generator d) := F.add_encode d Rps _
    dsimp only at hv₁
    rw [hpsPair, schnorrSigVerifyBits_encode, decide_eq_true_iff] at hv₁
    rw [hsigPair, schnorrSigVerifyBits_encode, decide_eq_true_iff] at hv₂
    have hext := extract_eq_of_verify (F.generator_ne_zero d)
      (H := fun _ _ _ => (ofBits (List.ofFn c₂) : ZMod (F.order d)))
      (pk := u) (m := msg) (t := t) (ps := ⟨Rps, _⟩) (sig := ⟨Rsig, _⟩) hv₁ hv₂ hR_carrier
    have hw_eq : (ofBits ((Decoder.bits.pair Decoder.bits).decode sig).2 +
        (F.order d - ofBits ((Decoder.bits.pair Decoder.bits).decode ps).2 % F.order d)) %
        F.order d = t.val := by
      have hcast : (((ofBits ((Decoder.bits.pair Decoder.bits).decode sig).2 +
          (F.order d - ofBits ((Decoder.bits.pair Decoder.bits).decode ps).2 % F.order d)) %
          F.order d : ℕ) : ZMod (F.order d)) = t := by
        simpa only [extract, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg,
          ← sub_eq_add_neg] using hext
      rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order d).pos), hcast]
    have htval : (t.val != 0) = true := bne_iff_ne.mpr (mt (ZMod.val_eq_zero t).mp ht)
    have hcomm : F.add (d, ((Decoder.bits.pair Decoder.bits).decode ps).1,
        F.schnorrCommitBits (d, t.val.bits)) = ((Decoder.bits.pair Decoder.bits).decode sig).1 := by
      rw [show t.val.bits = F.encScalar d t from rfl, schnorrCommitBits_encScalar, hR]
    simp only [schnorrExtractWit, hw_eq, hpreCanon, hsigCanon, hcomm, beq_self_eq_true, htval,
      Bool.and_self, ↓reduceIte]
    rfl
  · simp at hpre

/-! ### Cross-chain atomic-swap transfer and marginal unlinkability -/

private theorem zmod_eq_cast {q₁ q₂ : ℕ} (h : q₁ = q₂) (a : ℕ) (t : ZMod q₂)
    (ha : (a : ZMod q₂) = t) : (a : ZMod q₁) = (h ▸ t : ZMod q₁) := by
  subst h
  exact ha

/-- Two-party cross-chain atomic-swap transfer across two prime-order group families with matching
group order: given Bob's canonically framed adapted signature `sigB` for `psB` on chain 2 under
statement `t • g₂`, `F₂.schnorrExtractWit` extracts `some (F₂.encScalar d₂ t)` so `F₁.schnorrAdapt`
turns Alice's valid pre-signature `psA` on chain 1 into a valid signature accepted by
`F₁.schnorrROMVerify`. -/
theorem atomicSwap_extract_and_adapt_roOracle
    (F₁ F₂ : PrimeOrderGroupFamily) (d₁ : F₁.Desc) (d₂ : F₂.Desc)
    (hord : F₁.order d₁ = F₂.order d₂) (m₁ m₂ : ℕ)
    (u₁ : F₁.Carrier d₁) (u₂ : F₂.Carrier d₂) (t : ZMod (F₂.order d₂))
    (msg₁ msg₂ psA psB sigB : List Bool)
    (cA cA' : List (List Bool × BitString m₁))
    (cB cB₁ cB₂ : List (List Bool × BitString m₂))
    (hpreA : (true, cA') ∈ (ProbOracleComp.runWith (roWordReply m₁)
      (F₁.schnorrPreVerify d₁ m₁ (F₁.encode d₁ u₁)
        (F₁.encode d₁ ((hord ▸ t : ZMod (F₁.order d₁)) • F₁.generator d₁)) msg₁ psA) cA).support)
    (hpreB : (true, cB₁) ∈ (ProbOracleComp.runWith (roWordReply m₂)
      (F₂.schnorrPreVerify d₂ m₂ (F₂.encode d₂ u₂)
        (F₂.encode d₂ (t • F₂.generator d₂)) msg₂ psB) cB).support)
    (hsigB : (true, cB₂) ∈ (ProbOracleComp.runWith (roWordReply m₂)
      (F₂.schnorrROMVerify d₂ m₂ (F₂.encode d₂ u₂) msg₂ sigB) cB₁).support)
    (hsigBCanon : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode sigB) = sigB)
    (hRB : ((Decoder.bits.pair Decoder.bits).decode sigB).1 =
      F₂.add (d₂, ((Decoder.bits.pair Decoder.bits).decode psB).1,
        F₂.encode d₂ (t • F₂.generator d₂))) :
    F₂.schnorrExtractWit d₂ psB sigB = some (F₂.encScalar d₂ t) ∧
      ProbOracleComp.runWith (roWordReply m₁)
        (F₁.schnorrROMVerify d₁ m₁ (F₁.encode d₁ u₁) msg₁
          (F₁.schnorrAdapt d₁ psA ((F₂.schnorrExtractWit d₂ psB sigB).getD []))) cA' =
        PMF.pure (true, cA') := by
  have hext : F₂.schnorrExtractWit d₂ psB sigB = some (F₂.encScalar d₂ t) :=
    F₂.schnorrExtractWit_eq_some_of_verify d₂ m₂ u₂ t msg₂ psB sigB cB cB₁ cB₂
      hpreB hsigB hsigBCanon hRB
  refine ⟨hext, ?_⟩
  have henc₁ : F₂.encScalar d₂ t = F₁.encScalar d₁ (hord ▸ t : ZMod (F₁.order d₁)) := by
    have hlt₁ : t.val < F₁.order d₁ := by
      rw [hord]
      exact t.val_lt
    have hext₁ := zmod_eq_cast hord t.val t (ZMod.natCast_zmod_val t)
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ← hext₁,
      ZMod.val_natCast_of_lt hlt₁]
  rw [hext, Option.getD_some, henc₁]
  exact F₁.schnorrROMVerify_schnorrAdapt_of_preVerify d₁ m₁ u₁ (hord ▸ t) msg₁ psA cA cA' hpreA

private theorem runWith_schnorrAdapt_preSign (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x : ZMod (F.order d)) {t : ZMod (F.order d)} (ht : t ≠ 0)
    (msg : List Bool) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (do
        let ps ← F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg
        return F.schnorrAdapt d ps (F.encScalar d t)) state =
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind
        fun r =>
          (reply (encProd encBits encBits (msg, F.encode d ((r + t) • F.generator d))) state).map
            fun (c, st') =>
              (encProd encBits encBits (F.encode d ((r + t) • F.generator d),
                F.encScalar d (r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st') := by
  have hT : t • F.generator d ≠ 0 := by
    intro h0
    exact ht (F.smul_generator_injective d (by simpa using h0))
  rw [ProbOracleComp.runWith_bind, F.runWith_schnorrPreSign n d reply x hT msg state, PMF.bind_bind]
  congr 1 with r : 1
  rw [PMF.bind_map, add_smul]
  change (reply _ state).bind _ = (reply _ state).bind (PMF.pure ∘ _)
  refine congrArg (PMF.bind _) (funext fun ans : BitString m × Store => ?_)
  rcases ans with ⟨c, st'⟩
  have hs : (r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x) + t =
      r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x := by ring
  simp only [Function.comp_apply, ProbOracleComp.runWith_pure, preSign]
  rw [F.schnorrAdapt_encScalar d
    ⟨r • F.generator d, r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x⟩ ht]
  simp only [AdaptorSig.adapt, hs]

/-- **Marginal unlinkability**: for every secret key `x`, nonzero witness `t ≠ 0`, message `msg`,
and stateful `m`-bit hash oracle `reply`, adapting an honest pre-signature is within statistical
distance `(F.order d)⁻¹ + 2 / 2 ^ n` of generating a fresh standard Schnorr signature (jointly with
the final oracle state). Here `(F.order d)⁻¹ + 1 / 2 ^ n` comes from `sampleNonzeroExp` in
`schnorrPreSign`, `0` from shifting the uniform exponent via `uniformOfFintype_map_add_right`
(mirroring `AdaptorSig.preSignAdaptProb_eq_schnorrSignProb`), and `1 / 2 ^ n` from `sampleExp` in
`schnorrROMSign`. -/
theorem closeTo_schnorrAdapt_schnorrROMSign (n : ℕ) (d : F.Desc) {m : ℕ}
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString m))
    (x : ZMod (F.order d)) {t : ZMod (F.order d)} (ht : t ≠ 0)
    (msg : List Bool) (state : Store) :
    CloseTo
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (do
          let ps ← F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg
          return F.schnorrAdapt d ps (F.encScalar d t))
        state)
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.schnorrROMSign n d m (F.encScalar d x) msg)
        state)
      ((F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n : ℝ≥0) := by
  have hstep1 : CloseTo
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (do
          let ps ← F.schnorrPreSign n d m (F.encScalar d x) (F.encode d (t • F.generator d)) msg
          return F.schnorrAdapt d ps (F.encScalar d t)) state)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d ((r + t) • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d ((r + t) • F.generator d),
              F.encScalar d (r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st'))
      ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) := by
    rw [runWith_schnorrAdapt_preSign _ _ _ _ _ ht]
    exact ((F.closeTo_sampleNonzeroExp_uniform n d).symm).bind_left _
  have hideal :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d ((r + t) • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d ((r + t) • F.generator d),
              F.encScalar d (r + t + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st')) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d (r • F.generator d),
              F.encScalar d (r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st')) := by
    conv_rhs =>
      rw [← Probability.PMF.uniformOfFintype_map_add_right t, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    change (reply _ state).bind (PMF.pure ∘ _) = (reply _ state).bind (PMF.pure ∘ _)
    refine congrArg (PMF.bind _) (funext fun ⟨c, st'⟩ => ?_)
    simp only [Function.comp_apply]
  have hstep2 : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (reply (encProd encBits encBits (msg, F.encode d (r • F.generator d))) state).map
          fun (c, st') =>
            (encProd encBits encBits (F.encode d (r • F.generator d),
              F.encScalar d (r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x)), st'))
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.schnorrROMSign n d m (F.encScalar d x) msg) state)
      (1 / 2 ^ n : ℝ≥0) := by
    simpa only [schnorrWordROMScheme, SigmaProtocol.fiatShamir, schnorrWordSigma, PMF.bind_map,
      OracleComp.runWith_map, OracleComp.runWith_query, PMF.map_comp, Function.comp_def,
      Prod.map, id_eq, encScalar, Function.Embedding.coeFn_mk, encNat_apply] using
      F.closeTo_runWith_schnorrROMSign d reply n x (x • F.generator d) msg state
  rw [hideal] at hstep1
  have hsum : (((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      (((F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add,
      show ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) + 1 / 2 ^ n =
        (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n by ring]
  exact hsum ▸ hstep1.trans hstep2

end Cslib.Crypto.PrimeOrderGroupFamily
