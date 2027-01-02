/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Computational.HashAndSign
import CslibFrontier.Crypto.Computational.HashAndSign.Concrete

/-!
# Tests for the Collision-Resistant Hash-and-Sign Paradigm

Provides concrete instantiations of `HashAndSign.scheme`, `HashAndSign.collisionFinder`,
`HashAndSign.baseForger`, and `WordSignatureScheme.fixedPairForger` on explicit fixed-length
signature and compression schemes, verifies compact signature evaluation and verification on
arbitrary-length bit strings via Merkle–Damgård hashing, checks collision extraction from forgery
logs, demonstrates necessity of collision resistance against a constant hash family, and verifies
canonical `encProd encBits encBits` key framing validation in `HashAndSign.sign` and
`HashAndSign.verify` against malformed and same-length delimiter-malleated keys.
-/

namespace CslibFrontierTests.Crypto.HashAndSign

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete fixed-length signature scheme that echoes the `n`-bit message as its signature and
verifies equality `sig == msg`. -/
def echoSignatureScheme : SignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := sig == msg
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ msg _ sig hsig
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    exact beq_self_eq_true _

theorem sig_length_le_echoSignatureScheme (n : ℕ) (keys : List Bool × List Bool)
    (_ : keys ∈ (ProbComp.eval (echoSignatureScheme.keyGen n)).support)
    (msg : List Bool) (hmsg : msg.length = n) (sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (echoSignatureScheme.sign keys.2 msg)).support) :
    sig.length ≤ id n := by
  change sig ∈ (ProbComp.eval (pure msg)).support at hsig
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
  subst hsig
  exact hmsg.le

/-- Concrete `2n → n` XOR compression function: split `x` into two `k.length`-bit halves
(normalized via `padOrTake k.length`) and XOR them bitwise. -/
def xorCompress (k x : List Bool) : List Bool :=
  (padOrTake k.length (x.take k.length)).zipWith Bool.xor
    (padOrTake k.length (x.drop k.length))

theorem length_xorCompress (k x : List Bool) : (xorCompress k x).length = k.length := by
  simp [xorCompress]

theorem computableInPolyTime_xorCompress :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorCompress p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold xorCompress padOrTake
  polytime

theorem computableInPolyTime_mdXor :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => merkleDamgard xorCompress p.1 p.2)
      (encProd encBits encBits) encBits :=
  computableInPolyTime_merkleDamgard computableInPolyTime_xorCompress
    (fun k x _ => length_xorCompress k x)

theorem length_mdXor (s msg : List Bool) :
    (merkleDamgard xorCompress s msg).length = s.length :=
  length_merkleDamgard (fun x _ => length_xorCompress s x)

/-- Concrete `WordSignatureScheme` obtained by applying `HashAndSign.scheme` to
`echoSignatureScheme` and `merkleDamgard xorCompress`. -/
noncomputable def mdEchoWordScheme : WordSignatureScheme :=
  HashAndSign.scheme echoSignatureScheme (merkleDamgard xorCompress)
    computableInPolyTime_mdXor length_mdXor

-- Signing an arbitrary-length message under a packed key `(sk₀, s)` produces a raw 2-bit digest
-- signature with no per-signature hash-key overhead:
example : HashAndSign.sign echoSignatureScheme (merkleDamgard xorCompress)
      (encProd encBits encBits ([], [false, false])) [false, true] =
    pure [false, true] := by
  rw [HashAndSign.sign_encProd]
  rfl

-- Verification accepts the matching signature on `[false, true]` and rejects a modified message:
example : HashAndSign.verify echoSignatureScheme (merkleDamgard xorCompress)
      (encProd encBits encBits ([], [false, false])) [false, true] [false, true] = true := by
  rw [HashAndSign.verify_encProd]
  decide

example : HashAndSign.verify echoSignatureScheme (merkleDamgard xorCompress)
      (encProd encBits encBits ([], [false, false])) [] [false, true] = false := by
  rw [HashAndSign.verify_encProd]
  decide

-- Collision extraction from a forgery log: `[false, false]` and `[]` collide under
-- `merkleDamgard xorCompress [false, false]`, so `collisionOf` extracts `([false, false], [])`.
example : HashAndSign.collisionOf (merkleDamgard xorCompress) [false, false]
      (([false, false], [false, false]), [[false, true], []]) =
    ([false, false], []) := rfl

example : isCollision (merkleDamgard xorCompress) (fun _ _ => true) 2 [false, false]
      (HashAndSign.collisionOf (merkleDamgard xorCompress) [false, false]
        (([false, false], [false, false]), [[false, true], []])).1
      (HashAndSign.collisionOf (merkleDamgard xorCompress) [false, false]
        (([false, false], [false, false]), [[false, true], []])).2 = true :=
  HashAndSign.isCollision_collisionOf_of_isSome (merkleDamgard xorCompress)
    (by decide) (by decide)

/-- Concrete one-query collision forger with identity signature-length bound `bound n = n`. -/
abbrev idCollisionForger : Forger :=
  WordSignatureScheme.fixedPairForger id [] [true]

theorem isOraclePPT_idCollisionForger :
    IsOraclePPT (encProd encBits encBits) idCollisionForger :=
  WordSignatureScheme.isOraclePPT_fixedPairForger .id' [] [true]

-- Plain PPT and OraclePPT certificates for the two reduction adversaries of Theorem 13.4:
example : IsPPT (encProd encBits encBits)
    (HashAndSign.collisionFinder echoSignatureScheme (merkleDamgard xorCompress)
      computableInPolyTime_mdXor length_mdXor idCollisionForger) :=
  HashAndSign.isPPT_collisionFinder echoSignatureScheme (merkleDamgard xorCompress)
    computableInPolyTime_mdXor length_mdXor isOraclePPT_idCollisionForger

example : IsOraclePPT (encProd encBits encBits)
    (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) :=
  HashAndSign.isOraclePPT_baseForger (merkleDamgard xorCompress)
    computableInPolyTime_mdXor .id' isOraclePPT_idCollisionForger

-- Pointwise reduction inequality for `mdEchoWordScheme` against `idCollisionForger`:
example (n : ℕ) :
    Game.succProbability (ProbComp.eval (mdEchoWordScheme.eufCmaGame idCollisionForger n)) ≤
      Game.succProbability
        (ProbComp.eval (echoSignatureScheme.eufCmaGame
          (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) n)) +
      Game.succProbability
        (ProbComp.eval (collisionGame (merkleDamgard xorCompress) (fun _ _ => true)
          (HashAndSign.collisionFinder echoSignatureScheme (merkleDamgard xorCompress)
            computableInPolyTime_mdXor length_mdXor idCollisionForger) n)) :=
  HashAndSign.succProbability_eufCmaGame_le echoSignatureScheme (merkleDamgard xorCompress)
    computableInPolyTime_mdXor length_mdXor idCollisionForger n
    (sig_length_le_echoSignatureScheme n)

/-- Trivial length-preserving hash family that ignores the message and returns the key `s`. -/
def constHash (s _ : List Bool) : List Bool := s

theorem computableInPolyTime_constHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.fst encBits encBits

theorem length_constHash (s msg : List Bool) : (constHash s msg).length = s.length := rfl

-- Under `constHash`, `idCollisionForger` queries `[]` and forges on `[true]` with probability 1:
example (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        ((HashAndSign.scheme echoSignatureScheme constHash
            computableInPolyTime_constHash length_constHash).eufCmaGame
          idCollisionForger n)) = 1 :=
  HashAndSign.succProbability_eufCmaGame_fixedCollisionForger echoSignatureScheme constHash
    computableInPolyTime_constHash length_constHash (sig_length_le_echoSignatureScheme n)
    (List.cons_ne_nil true []) fun _ _ => rfl

/-- Instantiating Construction 13.3 with `constHash` is never `EUFCMA`-secure for any base
`SignatureScheme` `S`. -/
theorem not_eufCMA_constHash (S : SignatureScheme) :
    ¬ (HashAndSign.scheme S constHash computableInPolyTime_constHash length_constHash).EUFCMA :=
  HashAndSign.not_eufCMA_scheme_of_collision S constHash
    computableInPolyTime_constHash length_constHash (m₀ := []) (m₁ := [true])
    (List.cons_ne_nil true []) (fun _ => rfl)

-- Query-budget preservation for `HashAndSign.baseForger` on `idCollisionForger`:
example (n : ℕ) :
    Game.WithinAllQueries n 1
      (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) :=
  HashAndSign.withinAllQueries_baseForger (merkleDamgard xorCompress) id
    fun pk => WordSignatureScheme.isQueryBounded_fixedPairForger id [] [true] n pk

-- `1`-query concrete `< 1` refutation under `constHash` (`n = 3`, `ε = 1 / 2 < 1`):
example :
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval
        ((HashAndSign.scheme echoSignatureScheme constHash
          computableInPolyTime_constHash length_constHash).eufCmaGame A m))
      Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  HashAndSign.not_succWithin_eufCmaGame_of_collision echoSignatureScheme constHash
    computableInPolyTime_constHash length_constHash 3
    (sig_length_le_echoSignatureScheme 3) 1 (List.cons_ne_nil true []) (fun _ _ => rfl)
    (fun pk => WordSignatureScheme.isQueryBounded_fixedPairForger id [] [true] 3 pk)
    (by norm_num)

-- Unconditional `n = 0` refutation (`ε = 1 / 2 < 1`) for `mdEchoWordScheme`:
example :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (mdEchoWordScheme.eufCmaGame A m))
      Game.WithinAllQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  HashAndSign.not_succWithin_eufCmaGame_zero echoSignatureScheme (merkleDamgard xorCompress)
    computableInPolyTime_mdXor length_mdXor (sig_length_le_echoSignatureScheme 0) 1
    (fun pk => WordSignatureScheme.isQueryBounded_fixedPairForger id [false] [true] 0 pk)
    (by norm_num)

-- Concrete Merkle–Damgård hash-and-sign reduction (`2 ≤ n`):
example {n : ℕ} (hn : 2 ≤ n) :
    Game.succProbability (ProbComp.eval (mdEchoWordScheme.eufCmaGame idCollisionForger n)) ≤
      Game.succProbability
        (ProbComp.eval (echoSignatureScheme.eufCmaGame
          (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) n)) +
      Game.succProbability
        (ProbComp.eval (collisionGame xorCompress validCompressionInput
          (merkleDamgardWrapper xorCompress
            (HashAndSign.collisionFinder echoSignatureScheme (merkleDamgard xorCompress)
              computableInPolyTime_mdXor length_mdXor idCollisionForger)) n)) :=
  HashAndSign.succProbability_eufCmaGame_merkleDamgard_le echoSignatureScheme xorCompress
    computableInPolyTime_xorCompress (fun k x _ => length_xorCompress k x)
    (sig_length_le_echoSignatureScheme n) idCollisionForger hn

-- Per-adversary existential finite-control Merkle–Damgård hash-and-sign witness (`2 ≤ n`):
example :
    ∃ B : Probability.ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εh : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin
          (fun A m => ProbComp.eval (collisionGame xorCompress validCompressionInput A m))
          (WithinCollisionControl encBits) εh →
        ∀ {n : ℕ}, 2 ≤ n →
          Game.succProbability
              (ProbComp.eval (mdEchoWordScheme.eufCmaGame idCollisionForger n)) ≤
            Game.succProbability
              (ProbComp.eval (echoSignatureScheme.eufCmaGame
                (HashAndSign.baseForger (merkleDamgard xorCompress) id idCollisionForger) n)) +
            εh n B :=
  HashAndSign.exists_succProbability_eufCmaGame_merkleDamgard_le_of_control
    echoSignatureScheme xorCompress computableInPolyTime_xorCompress
    (fun k x _ => length_xorCompress k x) (fun {_} _ => sig_length_le_echoSignatureScheme _)
    isOraclePPT_idCollisionForger

/-! ### Canonical key-framing validation regressions -/

/-- Replace the terminating `false` of `delimit w` with `true`, preserving bit length while
breaking canonical `encProd encBits encBits` framing. -/
private def delimitTrailingTrue : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: delimitTrailingTrue w

private theorem delimitTrailingTrue_ne_delimit :
    ∀ w : List Bool, delimitTrailingTrue w ≠ delimit w
  | [] => by decide
  | b :: w => fun h => by
    simp only [delimitTrailingTrue, delimit_cons, List.cons.injEq, true_and] at h
    exact delimitTrailingTrue_ne_delimit w h

private theorem length_delimitTrailingTrue :
    ∀ w : List Bool, (delimitTrailingTrue w).length = (delimit w).length
  | [] => rfl
  | b :: w => by
    simp only [delimitTrailingTrue, delimit_cons, List.length_cons, length_delimitTrailingTrue w]

private theorem keyDecoder_delimitTrailingTrue :
    ∀ w : List Bool, HashAndSign.keyDecoder.decode (delimitTrailingTrue w) = (w, [])
  | [] => rfl
  | b :: w => by
    have ih := keyDecoder_delimitTrailingTrue w
    simp only [HashAndSign.keyDecoder, Decoder.pair, Decoder.bits, id_eq] at ih ⊢
    simp only [delimitTrailingTrue, undelimit_true_cons_cons, dropDelimited_true_cons_cons,
      Prod.mk.injEq] at ih ⊢
    exact ⟨congrArg (b :: ·) ih.1, ih.2⟩

/-- Any non-canonically framed key word fails closed in both `HashAndSign.verify` (`= false`)
and `HashAndSign.sign` (`= pure []`) across every base scheme `S` and hash function `H`. -/
theorem nonCanonical_key_rejected (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (k msg sig : List Bool)
    (hnc : ¬ ∃ k₀ s, encProd encBits encBits (k₀, s) = k) :
    HashAndSign.verify S H k msg sig = false ∧
    HashAndSign.sign S H k msg = pure [] := by
  have hne : (encProd encBits encBits (HashAndSign.keyDecoder.decode k) == k) = false :=
    beq_eq_false_iff_ne.mpr fun h => hnc ⟨_, _, h⟩
  refine ⟨?_, ?_⟩
  · simp only [HashAndSign.verify, hne, Bool.false_and]
  · simp only [HashAndSign.sign, hne, Bool.false_eq_true, ↓reduceIte]

/-- Same-length trailing-`true` frame malleation produces a strictly distinct word with identical
`keyDecoder.decode` output that fails closed under both `HashAndSign.verify` and
`HashAndSign.sign`. -/
theorem delimitTrailingTrue_rejected (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (k₀ msg sig : List Bool) :
    let k := encProd encBits encBits (k₀, [])
    let k' := delimitTrailingTrue k₀
    k' ≠ k ∧ k'.length = k.length ∧
    HashAndSign.keyDecoder.decode k' = (k₀, []) ∧
    HashAndSign.verify S H k' msg sig = false ∧
    HashAndSign.sign S H k' msg = pure [] := by
  intro k k'
  have hne : k' ≠ k := by
    simpa only [k', k, encProd_apply, encBits_apply, List.append_nil] using
      delimitTrailingTrue_ne_delimit k₀
  have hlen : k'.length = k.length := by
    simpa only [k', k, encProd_apply, encBits_apply, List.append_nil] using
      length_delimitTrailingTrue k₀
  have hdec : HashAndSign.keyDecoder.decode k' = (k₀, []) := keyDecoder_delimitTrailingTrue k₀
  have hnc : ¬ ∃ a s, encProd encBits encBits (a, s) = k' := by
    rintro ⟨a, s, heq⟩
    have hpair : (a, s) = (k₀, []) := by
      rw [← HashAndSign.keyDecoder.decode_enc (a, s), heq, hdec]
    exact hne (by simpa only [k, hpair] using heq.symm)
  have hrej := nonCanonical_key_rejected S H k' msg sig hnc
  exact ⟨hne, hlen, hdec, hrej.1, hrej.2⟩

/-- Honest `keyGen S 0` key pairs have empty hash key `s = []`, and their same-length
trailing-`true` malleations are strictly distinct words rejected by `verify` and `sign`. -/
theorem keyGen_zero_malleated_key_rejected (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (pk sk msg sig : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (HashAndSign.keyGen S 0)).support) :
    let pk' := delimitTrailingTrue (undelimit pk)
    let sk' := delimitTrailingTrue (undelimit sk)
    pk' ≠ pk ∧ pk'.length = pk.length ∧
    HashAndSign.verify S H pk' msg sig = false ∧
    sk' ≠ sk ∧ sk'.length = sk.length ∧
    HashAndSign.sign S H sk' msg = pure [] := by
  intro pk' sk'
  rcases HashAndSign.mem_support_keyGen S hkeys with ⟨⟨pk₀, sk₀⟩, _, s, hs, hpair⟩
  have hs0 : s = [] := List.eq_nil_of_length_eq_zero hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  subst hs0
  have huPk : undelimit (encProd encBits encBits (pk₀, [])) = pk₀ := by
    simp only [encProd_apply, encBits_apply, List.append_nil, undelimit_delimit]
  have huSk : undelimit (encProd encBits encBits (sk₀, [])) = sk₀ := by
    simp only [encProd_apply, encBits_apply, List.append_nil, undelimit_delimit]
  have hpk := delimitTrailingTrue_rejected S H pk₀ msg sig
  have hsk := delimitTrailingTrue_rejected S H sk₀ msg sig
  refine ⟨by simpa only [pk', huPk] using hpk.1, by simpa only [pk', huPk] using hpk.2.1,
    by simpa only [pk', huPk] using hpk.2.2.2.1, by simpa only [sk', huSk] using hsk.1,
    by simpa only [sk', huSk] using hsk.2.1, by simpa only [sk', huSk] using hsk.2.2.2.2⟩

/-- Short malformed key words `[]`, `[true]`, and `[true, false]` fail closed under both
`HashAndSign.verify` and `HashAndSign.sign` for every `S` and `H`. -/
theorem malformed_short_keys_rejected (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (msg sig : List Bool) :
    HashAndSign.verify S H [] msg sig = false ∧
    HashAndSign.verify S H [true] msg sig = false ∧
    HashAndSign.verify S H [true, false] msg sig = false ∧
    HashAndSign.sign S H [] msg = pure [] ∧
    HashAndSign.sign S H [true] msg = pure [] ∧
    HashAndSign.sign S H [true, false] msg = pure [] := by
  have h0 : (encProd encBits encBits (HashAndSign.keyDecoder.decode []) == []) = false := by
    decide
  have h1 : (encProd encBits encBits (HashAndSign.keyDecoder.decode [true]) == [true]) = false := by
    decide
  have h2 :
      (encProd encBits encBits (HashAndSign.keyDecoder.decode [true, false]) == [true, false]) =
        false := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [HashAndSign.verify, h0, Bool.false_and]
  · simp only [HashAndSign.verify, h1, Bool.false_and]
  · simp only [HashAndSign.verify, h2, Bool.false_and]
  · simp only [HashAndSign.sign, h0, Bool.false_eq_true, ↓reduceIte]
  · simp only [HashAndSign.sign, h1, Bool.false_eq_true, ↓reduceIte]
  · simp only [HashAndSign.sign, h2, Bool.false_eq_true, ↓reduceIte]

/-- Concrete discrimination between canonical `[false] = encProd encBits encBits ([], [])` and
malformed keys `[]` and `[true]`, as well as same-length delimiter-malleated keys on
`echoSignatureScheme` and `merkleDamgard xorCompress`. -/
theorem concrete_canonical_framing_discrimination :
    let pkCan := encProd encBits encBits ([true, false], [])
    let pkMal := delimitTrailingTrue [true, false]
    let skCan := encProd encBits encBits ([], [false, false])
    HashAndSign.verify echoSignatureScheme constHash [false] [] [] = true ∧
    HashAndSign.verify echoSignatureScheme constHash [] [] [] = false ∧
    HashAndSign.verify echoSignatureScheme constHash [true] [] [] = false ∧
    HashAndSign.verify echoSignatureScheme (merkleDamgard xorCompress) pkCan [false, true] [] =
      true ∧
    HashAndSign.verify echoSignatureScheme (merkleDamgard xorCompress) pkMal [false, true] [] =
      false ∧
    pkMal ≠ pkCan ∧ pkMal.length = pkCan.length ∧
    HashAndSign.verify echoSignatureScheme (merkleDamgard xorCompress) skCan [false, true]
      [false, true] = true ∧
    HashAndSign.verify echoSignatureScheme (merkleDamgard xorCompress) [true, false, true]
      [false, true] [false, true] = false ∧
    HashAndSign.sign echoSignatureScheme (fun _ _ => [true]) [false] [] = pure [true] ∧
    HashAndSign.sign echoSignatureScheme (fun _ _ => [true]) [] [] = pure [] ∧
    HashAndSign.sign echoSignatureScheme (fun _ _ => [true]) [true] [] = pure [] ∧
    ProbComp.eval (HashAndSign.sign echoSignatureScheme (fun _ _ => [true]) [false] []) ≠
      ProbComp.eval (HashAndSign.sign echoSignatureScheme (fun _ _ => [true]) [true] []) ∧
    HashAndSign.sign echoSignatureScheme (merkleDamgard xorCompress) skCan [false, true] =
      pure [false, true] ∧
    HashAndSign.sign echoSignatureScheme (merkleDamgard xorCompress) [true, false, true]
      [false, true] = pure [] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro h
  have hval := congrArg (fun p : PMF (List Bool) => p [true]) h
  simp only [HashAndSign.sign, HashAndSign.keyDecoder, Decoder.pair, Decoder.bits, id_eq,
    encProd_apply, encBits_apply, echoSignatureScheme] at hval
  norm_num at hval

end CslibFrontierTests.Crypto.HashAndSign
