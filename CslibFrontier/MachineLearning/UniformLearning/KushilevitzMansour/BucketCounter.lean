/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.QueryTime
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Countdown
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.EncLen

/-!
# A streaming oracle machine for estimating one Fourier bucket weight

The state contains two masks, a mode bit, a round count and binary counters. When the
Hoeffding budget reaches the number of possible triples, enumerate them all.
Thus even at arbitrarily high confidence the counters have length O(n).

## Main results

* `BucketCounter.time_estimate` certifies preparation and the countdown loop.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Cslib.Probability Turing.MultiTapeTM

/-- State of the two-query bucket estimator. -/
structure BucketCounter where
  /-- Indicator of the coordinates fixed by the bucket. -/
  fixedMask : List Bool
  /-- Indicator of the parity within those coordinates. -/
  parityMask : List Bool
  /-- Use the indexed triple in place of a random one. -/
  exhaustive : Bool
  /-- Total number of votes, retained for decoding the final tally. -/
  rounds : ℕ
  /-- Rounds left. -/
  remaining : ℕ
  /-- Number of negative votes so far. -/
  negatives : ℕ

/-- Framed masks, mode bit and binary counts, with the negative count unframed. -/
enc_structure encBucketCounter : BucketCounter where
  fixedMask : encBits, parityMask : encBits, exhaustive : encBool,
  rounds : encNat, remaining : encNat, negatives : encNat

namespace BucketCounter

/-- Enumerate the three n-bit words by the base-2^n digits of j. -/
@[expose] def indexed (n j : ℕ) : KMTriplet :=
  let b := 2 ^ n
  (lowBits n (j / (b * b)), lowBits n ((j % (b * b)) / b), lowBits n (j % (b * b) % b))

/-- Choose each bit of x or z according to the corresponding mask bit. -/
@[expose] def splice (w x z : List Bool) : List Bool :=
  (w.zipWith Bool.and x).zipWith Bool.or (w.zipWith (fun a b => !a && b) z)

/-- Splicing two `n`-bit word encodings along `indicatorList J` implements `J.piecewise`. -/
theorem splice_indicatorList {n : ℕ} (J : Finset (Fin n)) (x z : BitString n) :
    splice (indicatorList J) (List.ofFn x) (List.ofFn z) = List.ofFn (J.piecewise x z) := by
  refine List.ext_getElem (by simp [splice]) fun i hi hj => ?_
  simp only [splice, List.getElem_zipWith, List.getElem_ofFn, indicatorList, Finset.piecewise]
  split <;> simp_all

/-- Update both counters using the sign of a single vote. -/
@[expose] def tick (s : BucketCounter) (v : Bool) : BucketCounter :=
  { s with remaining := s.remaining - 1, negatives := if v then s.negatives + 1 else s.negatives }

/-- Use one random triple or, in exhaustive mode, the next triple in descending order. -/
@[expose] def chooseWords (s : BucketCounter) (t : KMTriplet) :=
  if s.exhaustive then indexed s.fixedMask.length (s.remaining - 1) else t

/-- Query the two recombinations and count a negative product. -/
@[expose] noncomputable def step (s : BucketCounter) : FunctionOracleComp Unit BucketCounter := do
  let t ← ProbOracleComp.sample (sampleWords s.fixedMask.length)
  let (x, y, z) := s.chooseWords t
  let a ← List.take 1 <$> ProbOracleComp.query ((), splice s.fixedMask x z)
  let b ← List.take 1 <$> ProbOracleComp.query ((), splice s.fixedMask y z)
  pure (s.tick ((a.headD false ^^ listDot x s.parityMask) ^^
    (b.headD false ^^ listDot y s.parityMask)))

/-- Run down the counter, returning the final state including the tally. -/
@[expose] noncomputable def run (s : BucketCounter) : FunctionOracleComp Unit BucketCounter :=
  OracleComp.iterate s.remaining step s

private abbrev encTriple := encProd encBits (encProd encBits encBits)

open ComputableInPolyTime in
private theorem indexed_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => indexed p.1 p.2)
      (encProd encUnary encNat) encTriple := by
  have hn := fst encUnary encNat
  have hb := binary_two_pow.comp hn
  have hbb := binary_mul.comp (hb.prod hb)
  have hj := snd encUnary encNat
  have hr := binary_mod' hj hbb
  exact (bitsLow hn (binary_div' hj hbb)).prod
    ((bitsLow hn (binary_div' hr hb)).prod (bitsLow hn (binary_mod' hr hb)))

open ComputableInPolyTime in
private theorem choose_poly :
    ComputableInPolyTime (fun p : BucketCounter × KMTriplet => p.1.chooseWords p.2)
      (encProd encBucketCounter encTriple) encTriple := by
  unfold chooseWords
  apply ComputableInPolyTime.ite (encC := encBool) (by polytime) _ (snd _ _)
  exact indexed_poly.comp ((by polytime : ComputableInPolyTime
    (fun p : BucketCounter × KMTriplet => p.1.fixedMask.length)
    (encProd encBucketCounter encTriple) encUnary).prod (binary_sub' (by polytime) (const 1)))

private theorem step_ppt : IsOraclePPTOn encBucketCounter encBucketCounter step := by
  have hsample := isPPTOn_sampleWords
  have hread : IsOraclePPTOn (Operation := Unit) encBits encBits
      (fun x => List.take 1 <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hc := choose_poly
  unfold encTriple at hc
  have ht : ComputableInPolyTime (fun p : BucketCounter × Bool => p.1.tick p.2)
      (encProd encBucketCounter encBool) encBucketCounter := by
    unfold tick
    polytime
  unfold step splice
  realize_ppt

private theorem step_support (s t : BucketCounter) (h : t ∈ OracleComp.support (step s)) :
    ∃ v, t = s.tick v := by
  supp_cases h [step] with ⟨x, _, a, _, b, _, rfl⟩
  exact ⟨_, rfl⟩

/-- Bound for every intermediate state, allowing the negative tally to
increase by the number of remaining rounds. -/
@[expose] def width (s : BucketCounter) :=
  (encBucketCounter s).length + (encNat s.remaining).length + 1

/-- Size of the space of ordered triples. -/
@[expose] def population (n : ℕ) : ℕ := 2 ^ n * (2 ^ n * 2 ^ n)

/-- Two indicator masks followed by inverse accuracy and logarithmic confidence. -/
abbrev Request := List Bool × List Bool × ℕ × ℕ

/-- The accuracy parameter is unary and the confidence parameter is binary. -/
abbrev encRequest := encProd encBits (encProd encBits (encProd encUnary encNat))

/-- Set the counter from the precisions and choose between sampling and enumeration.
Returns `none` if the masks have unequal length or either precision parameter is zero. -/
@[expose] def prepare (p : Request) : Option BucketCounter :=
  let (j, s, a, b) := p
  if j.length = s.length ∧ 0 < a ∧ 0 < b then
    let m := b * (2 * a * a)
    let cap := population j.length
    some ⟨j, s, decide (cap ≤ m), min m cap, min m cap, 0⟩
  else
    none

/-- Estimate a bucket weight from the two masks and precisions, returning `none` on
mismatched mask lengths or zero precision parameters. -/
@[expose] noncomputable def estimate (p : Request) :
    FunctionOracleComp Unit (Option BucketCounter) :=
  match prepare p with
  | none => pure none
  | some s => some <$> s.run

private abbrev encOpt := Cslib.Encoding.encOption encBucketCounter

open ComputableInPolyTime in
private theorem toCslibOpt :
    ComputableInPolyTime (id : Option BucketCounter → Option BucketCounter)
      (encSilentOption encBucketCounter) encOpt :=
  (ComputableInPolyTime.ite (optionIsNone id') (const [false])
    (encoding_comp id')).of_enc_eq fun o => by cases o <;> rfl

open ComputableInPolyTime in
private theorem prepare_poly : ComputableInPolyTime prepare encRequest encOpt := by
  have hb := binary_two_pow.comp (by polytime :
    ComputableInPolyTime (fun p : Request => p.1.length) encRequest encUnary)
  have hc := binary_mul.comp (hb.prod (binary_mul.comp (hb.prod hb)))
  have hconf : ComputableInPolyTime (fun p : Request => p.2.2.2) encRequest encNat := by polytime
  have hu := unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun p : Request => p.2.2.1) encRequest encUnary)
  have hm := binary_mul.comp
    (hconf.prod (binary_mul.comp ((binary_mul.comp ((const 2).prod hu)).prod hu)))
  have hcond := (((by polytime : ComputableInPolyTime
    (fun p : Request => decide (p.1.length = p.2.1.length) && decide (0 < p.2.2.1))
    encRequest encBool).bool_and' (binary_lt' (const 0) hconf)).of_enc_eq
      (g := fun p : Request => decide (p.1.length = p.2.1.length ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2))
      fun p => congrArg encBool (by simp only [Bool.decide_and, Bool.and_assoc]))
  exact toCslibOpt.comp (ite_decide hcond ((optionSome encBucketCounter).comp
    (encBucketCounter_mk_polyTime (fst _ _) ((fst _ _).comp (snd _ _))
      (binary_le' hc hm) (binary_min' hm hc) (binary_min' hm hc) (const 0))) (const none))

open ComputableInPolyTime in
/-- One halting oracle machine validates the request and computes the budget, then runs in time
linear in the capped count times a polynomial in the maximum state width. -/
theorem time_estimate :
    ∃ P Q : ℕ → ℕ, PolynomiallyBounded P ∧ PolynomiallyBounded Q ∧
      ComputesOracleInTimeOn encRequest (Cslib.Encoding.encOption encBucketCounter)
        (fun p => P (encRequest p).length +
          ((prepare p).elim 0 remaining + 1) * Q ((prepare p).elim 0 width)) estimate := by
  let stepOpt : Option BucketCounter → FunctionOracleComp Unit (Option BucketCounter) :=
    fun o => o.elim (pure none) (fun s => some <$> step s)
  have hfrom : ComputableInPolyTime (id : Option BucketCounter → Option BucketCounter)
      encOpt (encSilentOption encBucketCounter) :=
    (ComputableInPolyTime.ite ((by polytime :
        ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool).comp
      (encoding_comp id')) (encoding_comp id') (const [])).of_enc_eq fun o => by cases o <;> rfl
  have hstepOpt : IsOraclePPTOn encOpt encOpt stepOpt :=
    (((IsOraclePPTOn.optionElim (onNone := fun _ => pure none)
      (onSome := fun _ s => some <$> step s) id' (by realize_ppt)
      ((step_ppt.preprocess (snd _ _)).map (optionSome encBucketCounter))).preprocess hfrom).map
      toCslibOpt).of_eq fun _ => by simp [stepOpt]
  have htest : ComputableInPolyTime
      (fun o : Option BucketCounter => decide (o.elim 0 remaining = 0)) encOpt encBool :=
    (((optionElimWithInput (encC := encBool) (body := fun _ s => decide (s.remaining = 0))
      id' (const true) (by polytime)).comp hfrom).of_enc_eq fun o => by cases o <;> rfl)
  have hiter (k : ℕ) : ∀ s,
      OracleComp.iterate k stepOpt (some s) = some <$> OracleComp.iterate k step s := by
    induction k with
    | zero => exact fun s => by simp [OracleComp.iterate]
    | succ k ih =>
      intro s
      rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind]
      simp only [stepOpt, Option.elim_some, bind_map_left, map_bind, ih]
  obtain ⟨P, Q, hP, hQ, hcomp⟩ := hstepOpt.exists_time_iterate_to_zero
    (remaining := fun o => o.elim 0 remaining) (size := fun o => o.elim 0 width + 1)
    prepare_poly (fun o => by cases o <;> simp [encOpt]) htest
    (fun | none, hs, _, _ => absurd hs (Nat.not_lt_zero 0)
         | some s, hs, _, hu => by
           obtain ⟨t, ht, rfl⟩ := by simpa [stepOpt] using hu
           obtain ⟨_, rfl⟩ := step_support s t ht
           exact Nat.sub_add_cancel hs)
    (fun o i p => match o, p with
      | none, none => True
      | some s, some t => t.fixedMask = s.fixedMask ∧ t.parityMask = s.parityMask ∧
          t.remaining ≤ s.remaining ∧ t.rounds = s.rounds ∧ t.negatives ≤ s.negatives + i
      | _, _ => False)
    (fun | none => trivial | some _ => ⟨rfl, rfl, le_rfl, rfl, le_rfl⟩)
    (fun | none, _, none, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
         | none, _, some _, _, ht, _, _ | some _, _, none, _, ht, _, _ => ht.elim
         | some s, i, some t, _, ht, _, hu => by
           obtain ⟨w, hw, rfl⟩ := by simpa [stepOpt] using hu
           obtain ⟨v, rfl⟩ := step_support t w hw
           exact ⟨ht.1, ht.2.1, (Nat.sub_le _ _).trans ht.2.2.1, ht.2.2.2.1, by
             cases v <;> simp [tick] <;> omega⟩)
    (fun | none, _, none, _, _ => by simp [encOpt]
         | none, _, some _, _, ht | some _, _, none, _, ht => ht.elim
         | some s, i, some t, hi, ht => by
           have hr := length_encNat_mono ht.2.2.1
           have hv := (length_encNat_mono (show t.negatives ≤ s.negatives + s.remaining from
             ht.2.2.2.2.trans (Nat.add_le_add_left hi _))).trans (length_encNat_add_le_add _ _)
           simp only [encOpt, Cslib.Encoding.encOption_some, List.length_cons, Option.elim_some]
           enc_len [width, encBucketCounter_apply, encBucketCounterFields, ht.1, ht.2.1,
             ht.2.2.2.1])
  have heq : (fun p => OracleComp.iterate ((prepare p).elim 0 remaining) stepOpt (prepare p)) =
      estimate := funext fun p => by cases hp : prepare p <;> simp [estimate, hp, run, hiter]
  rw [heq] at hcomp
  exact ⟨P, fun n => Q (n + 1), hP, hQ.comp (by fun_prop), hcomp⟩

end BucketCounter

end Cslib.MachineLearning.UniformLearning
