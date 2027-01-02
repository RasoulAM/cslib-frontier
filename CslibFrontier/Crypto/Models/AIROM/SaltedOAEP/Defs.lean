/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Probability.PMF.Uniform

/-!
# Salted Two-Round Bellare-Rogaway OAEP PKE: Definitions and Query Bounds

This module defines salted two-round Bellare-Rogaway Optimal Asymmetric Encryption Padding
(`OAEP`) public-key encryption over an abstract keyed trapdoor bijection family
`f : PK -> (BitString k0 x BitString (mLen + k1)) Equiv (BitString k0 x BitString (mLen + k1))`,
using a single domain-separated salted random oracle
`Phi : Salt x ((PK x BitString k0) + (PK x BitString (mLen + k1))) -> SaltedOAEPOut k0 mLen k1`
encoding two independent random oracles:

* `G(a, pk, r) := (Phi (a, Sum.inl (pk, r))).gOut : BitString (mLen + k1)` masking `m || 0^k1`;
* `H(a, pk, s) := (Phi (a, Sum.inr (pk, s))).hOut : BitString k0` masking `r`.

Encryption computes `s := (m || 0^k1) + G(a, pk, r)`, `t := r + H(a, pk, s)`, and outputs
`ct := f pk (t, s)`. Trapdoor decryption inverts `f pk`, unmasks `r := t + H(a, pk, s)` and
`padded := s + G(a, pk, r)`, verifies the `k1` trailing zero bits (`BitString.sndBits padded = 0`),
and returns `some (BitString.fstBits padded)`.

The module also defines:

* The two-stage IND-CPA / IND$-CPA experiments (`saltedOAEPRealSelExperiment`,
  `saltedOAEPRealExperiment`, `saltedOAEPLRExperiment`, `saltedOAEPUniformExperiment`) and their
  `AI-ROM` games (`saltedOAEPRealGame`, `saltedOAEPLRGame`, `saltedOAEPUniformGame`).
* The explicit trapdoor-free full-domain one-wayness inverter reduction `saltedOAEPInverter`
  (scanning logged `(G, H)` query pairs for `(r' + outH.hOut, s')` inverting `fwd pk`), the
  standard one-wayness inversion experiment `saltedOAEPOwfInvertExperiment`, and the game wrappers
  `saltedOAEPOwfInvertGame` (`BF-ROM`) and `saltedOAEPRomOwfInvertGame` (pure `ROM`).
* Exact query-budget preservation theorems for all experiments and for `saltedOAEPInverter`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOAEPQuery`, `Cslib.Crypto.AIROM.SaltedOAEPDomain`,
  `Cslib.Crypto.AIROM.SaltedOAEPOut`, `Cslib.Crypto.AIROM.saltedOAEPOutEquiv`: domain-separated
  oracle domain and output record.
* `Cslib.Crypto.AIROM.saltedOAEPPad`, `Cslib.Crypto.AIROM.saltedOAEPG`,
  `Cslib.Crypto.AIROM.saltedOAEPH`, `Cslib.Crypto.AIROM.saltedOAEPFeistel`,
  `Cslib.Crypto.AIROM.saltedOAEPEnc`, `Cslib.Crypto.AIROM.saltedOAEPDec`: two-round OAEP Feistel
  bijection, encryption, and trapdoor decryption.
* `Cslib.Crypto.AIROM.SaltedOAEPChallenge`, `Cslib.Crypto.AIROM.SaltedOAEPOnline`,
  `Cslib.Crypto.AIROM.SaltedOAEPAdversary`: two-stage IND-CPA adversary interface.
* `Cslib.Crypto.AIROM.saltedOAEPRealSelExperiment`, `Cslib.Crypto.AIROM.saltedOAEPRealExperiment`,
  `Cslib.Crypto.AIROM.saltedOAEPLRExperiment`, `Cslib.Crypto.AIROM.saltedOAEPUniformExperiment`:
  IND-CPA and IND$-CPA experiments.
* `Cslib.Crypto.AIROM.saltedOAEPRealGame`, `Cslib.Crypto.AIROM.saltedOAEPLRGame`,
  `Cslib.Crypto.AIROM.saltedOAEPUniformGame`: the corresponding `AI-ROM` games.
* `Cslib.Crypto.AIROM.extractOAEPPreimage`, `Cslib.Crypto.AIROM.saltedOAEPInverter`,
  `Cslib.Crypto.AIROM.saltedOAEPOwfInvertExperiment`,
  `Cslib.Crypto.AIROM.saltedOAEPOwfInvertGame`, `Cslib.Crypto.AIROM.saltedOAEPRomOwfInvertGame`:
  explicit OWF inverter reduction, inversion experiment, and scope-disclosed game wrappers.

## Main results

* `Cslib.Crypto.AIROM.saltedOAEPDec_enc`: exact decryption correctness for all `k0, mLen, k1`.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedOAEPInverter`: `saltedOAEPInverter` makes at most
  `2 * T` oracle queries for any per-stage `T`-query adversary.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedOAEPRealSelExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedOAEPRealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedOAEPLRExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedOAEPUniformExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedOAEPOwfInvertExperiment`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Oracle Domain, Output Record, and Two-Round OAEP Primitives -/

/-- Domain-separated per-salt query input: `Sum.inl (pk, r)` queries the mask generator `G`, and
`Sum.inr (pk, s)` queries the seed mask `H`. -/
public abbrev SaltedOAEPQuery (PK : Type) (k0 mLen k1 : ℕ) : Type :=
  (PK × BitString k0) ⊕ (PK × BitString (mLen + k1))

/-- Full domain of the salted two-round OAEP random oracle `Phi`. -/
public abbrev SaltedOAEPDomain (Salt PK : Type) (k0 mLen k1 : ℕ) : Type :=
  Salt × SaltedOAEPQuery PK k0 mLen k1

/-- Output of the domain-separated salted OAEP random oracle: `gOut` supplies the `(mLen + k1)`-bit
mask for `G`-queries (`Sum.inl`) and `hOut` supplies the `k0`-bit mask for `H`-queries
(`Sum.inr`). -/
public structure SaltedOAEPOut (k0 mLen k1 : ℕ) where
  /-- Mask output of `G` in `BitString (mLen + k1)`. -/
  gOut : BitString (mLen + k1)
  /-- Mask output of `H` in `BitString k0`. -/
  hOut : BitString k0
  deriving DecidableEq

/-- Equivalence between `SaltedOAEPOut k0 mLen k1` and `BitString (mLen + k1) x BitString k0`. -/
@[expose] public def saltedOAEPOutEquiv (k0 mLen k1 : ℕ) :
    SaltedOAEPOut k0 mLen k1 ≃ BitString (mLen + k1) × BitString k0 where
  toFun o := (o.gOut, o.hOut)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public noncomputable instance instFintypeSaltedOAEPOut (k0 mLen k1 : ℕ) :
    Fintype (SaltedOAEPOut k0 mLen k1) :=
  Fintype.ofEquiv _ (saltedOAEPOutEquiv k0 mLen k1).symm

public instance instNonemptySaltedOAEPOut (k0 mLen k1 : ℕ) :
    Nonempty (SaltedOAEPOut k0 mLen k1) :=
  ⟨⟨fun _ => false, fun _ => false⟩⟩

/-- Marginal distribution of `SaltedOAEPOut.gOut` under `PMF.uniformOfFintype` is uniform on
`BitString (mLen + k1)`. -/
public theorem uniformOfFintype_map_saltedOAEPOut_gOut (k0 mLen k1 : ℕ) :
    (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).map SaltedOAEPOut.gOut =
      PMF.uniformOfFintype (BitString (mLen + k1)) := by
  have hcomp : SaltedOAEPOut.gOut = Prod.fst ∘ saltedOAEPOutEquiv k0 mLen k1 := rfl
  rw [hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv,
    Probability.PMF.uniformOfFintype_prod_map_fst]

/-- Marginal distribution of `SaltedOAEPOut.hOut` under `PMF.uniformOfFintype` is uniform on
`BitString k0`. -/
public theorem uniformOfFintype_map_saltedOAEPOut_hOut (k0 mLen k1 : ℕ) :
    (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).map SaltedOAEPOut.hOut =
      PMF.uniformOfFintype (BitString k0) := by
  have hcomp : SaltedOAEPOut.hOut = Prod.snd ∘ saltedOAEPOutEquiv k0 mLen k1 := rfl
  rw [hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv,
    Probability.PMF.uniformOfFintype_prod_map_snd]

/-- Zero-padding map `m |-> m || 0^k1` in `BitString (mLen + k1)`. -/
@[expose] public def saltedOAEPPad {mLen k1 : ℕ} (m : BitString mLen) : BitString (mLen + k1) :=
  Fin.append m (fun _ => false)

/-- Domain-separated `G`-oracle projection `(Phi (a, Sum.inl (pk, r))).gOut`. -/
@[expose] public def saltedOAEPG {Salt PK : Type} {k0 mLen k1 : ℕ}
    (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0) : BitString (mLen + k1) :=
  (Φ (a, Sum.inl (pk, r))).gOut

/-- Domain-separated `H`-oracle projection `(Phi (a, Sum.inr (pk, s))).hOut`. -/
@[expose] public def saltedOAEPH {Salt PK : Type} {k0 mLen k1 : ℕ}
    (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (a : Salt) (pk : PK) (s : BitString (mLen + k1)) : BitString k0 :=
  (Φ (a, Sum.inr (pk, s))).hOut

/-- The two-round OAEP Feistel transform `(r, pm) |-> (r + H(a, pk, s), s)` with
`s := pm + G(a, pk, r)` is a bijection on `BitString k0 x BitString (mLen + k1)` for every fixed
oracle `Phi`, salt `a`, and public key `pk`. -/
@[expose] public def saltedOAEPFeistel {Salt PK : Type} {k0 mLen k1 : ℕ}
    (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (a : Salt) (pk : PK) :
    (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)) where
  toFun p :=
    let (r, pm) := p
    let s := pm + saltedOAEPG Φ a pk r
    (r + saltedOAEPH Φ a pk s, s)
  invFun q :=
    let (t, s) := q
    let r := t + saltedOAEPH Φ a pk s
    (r, s + saltedOAEPG Φ a pk r)
  left_inv p := by
    rcases p with ⟨r, pm⟩
    simp [BitString.add_cancel_right]
  right_inv q := by
    rcases q with ⟨t, s⟩
    simp [BitString.add_cancel_right]

/-- Salted two-round Bellare-Rogaway OAEP encryption with explicit seed `r`. -/
@[expose] public def saltedOAEPEnc {Salt PK : Type} {k0 mLen k1 : ℕ}
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0) (m : BitString mLen) :
    BitString k0 × BitString (mLen + k1) :=
  f pk (saltedOAEPFeistel Φ a pk (r, saltedOAEPPad (k1 := k1) m))

/-- Salted two-round Bellare-Rogaway OAEP trapdoor decryption: inverts `f pk` and the two-round
Feistel pad, checks the `k1` trailing zero-padding bits, and returns `some m` on valid padding. -/
@[expose] public def saltedOAEPDec {Salt PK : Type} {k0 mLen k1 : ℕ}
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (a : Salt) (pk : PK) (ct : BitString k0 × BitString (mLen + k1)) :
    Option (BitString mLen) :=
  let (_, padded) := (saltedOAEPFeistel Φ a pk).symm ((f pk).symm ct)
  if BitString.sndBits padded = fun _ => false then some (BitString.fstBits padded) else none

/-- **Decryption Correctness.** Decrypting an honestly encrypted OAEP ciphertext recovers `some m`
for every `k0, mLen, k1 : Nat`. -/
@[simp] public theorem saltedOAEPDec_enc {Salt PK : Type} {k0 mLen k1 : ℕ}
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0) (m : BitString mLen) :
    saltedOAEPDec f Φ a pk (saltedOAEPEnc f Φ a pk r m) = some m := by
  simp [saltedOAEPDec, saltedOAEPEnc, saltedOAEPPad]

/-! ### Two-Stage Adversary Interface, Experiments, and Explicit OWF Inverter -/

/-- Challenge input delivered to a two-stage salted OAEP adversary: public salt `salt`, public key
`pk`, and `stage2 = none` in stage 1 (find) or `stage2 = some (st, ct)` in stage 2 (guess). -/
public structure SaltedOAEPChallenge (Salt PK State : Type) (k0 mLen k1 : ℕ) where
  /-- Public salt sampled for the experiment. -/
  salt : Salt
  /-- Public key of the trapdoor bijection family. -/
  pk : PK
  /-- Stage-2 state and challenge ciphertext (`none` during stage 1). -/
  stage2 : Option (State × (BitString k0 × BitString (mLen + k1)))

/-- Online two-stage IND-CPA adversary callback for salted OAEP. -/
public abbrev SaltedOAEPOnline (Salt PK State Req : Type) (k0 mLen k1 : ℕ) : Type :=
  SaltedOAEPChallenge Salt PK State k0 mLen k1 →
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      ((Req × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for two-stage salted OAEP IND-CPA / IND$-CPA games. -/
public abbrev SaltedOAEPAdversary (Salt PK State Req : Type) (k0 mLen k1 S : ℕ) : Type :=
  AIROMAdversary (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) S
    (SaltedOAEPChallenge Salt PK State k0 mLen k1) ((Req × State) ⊕ Bool)

section Bodies

variable {Salt PK State Req : Type} {k0 mLen k1 : ℕ}

/-- Stage-2 (guess) invocation returning `b` on `Sum.inr b` and `false` on `Sum.inl _`. -/
@[expose] public noncomputable def saltedOAEPStage2
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (st : State) (ct : BitString k0 × BitString (mLen + k1)) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool := do
  match ← B ⟨a, pk, some (st, ct)⟩ with
  | .inr b => pure b
  | .inl _ => pure false

/-- Fixed-`(a, pk, r)` real two-round OAEP body querying `G(a, pk, r)` and `H(a, pk, s)`. -/
@[expose] public noncomputable def saltedOAEPRealBody
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool := do
  match ← B ⟨a, pk, none⟩ with
  | .inr b => pure b
  | .inl (req, st) =>
    let gVal ← ProbOracleComp.query (a, Sum.inl (pk, r))
    let s := saltedOAEPPad (k1 := k1) (sel req) + gVal.gOut
    let hVal ← ProbOracleComp.query (a, Sum.inr (pk, s))
    let t := r + hVal.hOut
    saltedOAEPStage2 B a pk st (f pk (t, s))

/-- Fixed-`(a, pk, y)` blind two-stage body ignoring `req` and passing ciphertext `y`. -/
@[expose] public noncomputable def saltedOAEPBlindBody
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (y : BitString k0 × BitString (mLen + k1)) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool := do
  match ← B ⟨a, pk, none⟩ with
  | .inr b => pure b
  | .inl (_, st) => saltedOAEPStage2 B a pk st y

/-- Pure full-domain preimage extractor for salted OAEP: scans all pairs of logged `G`-queries
`(a, Sum.inl (pk, r'))` and `H`-queries `((a, Sum.inr (pk, s')), outH)` on `(a, pk)` for a pair
satisfying `fwd (r' + outH.hOut, s') = y`. Uses only forward evaluations of `fwd`. -/
@[expose] public def extractOAEPPreimage [DecidableEq Salt] [DecidableEq PK]
    (fwd : BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    (a : Salt) (pk : PK) (y : BitString k0 × BitString (mLen + k1))
    (log : List (SaltedOAEPDomain Salt PK k0 mLen k1 × SaltedOAEPOut k0 mLen k1)) :
    Option (BitString k0 × BitString (mLen + k1)) :=
  log.findSome? fun
    | ((a₁, Sum.inl (pk₁, r')), _) =>
      if a₁ = a ∧ pk₁ = pk then
        log.findSome? fun
          | ((a₂, Sum.inr (pk₂, s')), outH) =>
            if a₂ = a ∧ pk₂ = pk ∧ fwd (r' + outH.hOut, s') = y then
              some (r' + outH.hOut, s')
            else none
          | _ => none
      else none
    | _ => none

/-- **Explicit OWF Inverter Reduction for Salted OAEP.** Given `(pk, y)` and forward access only
(`fwd : PK -> X -> X`, no trapdoor), samples a fresh public salt `a <- Salt`, runs the online
adversary `B` on the blind challenge `y` while logging all random-oracle queries via `logHandler`,
and extracts a candidate preimage `(r' + outH.hOut, s')` via `extractOAEPPreimage`. -/
@[expose] public noncomputable def saltedOAEPInverter
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq PK]
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    PK × (BitString k0 × BitString (mLen + k1)) →
      ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
        (Option (BitString k0 × BitString (mLen + k1))) :=
  fun (pk, y) => do
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let (_, log) ←
      (simulateState logHandler (saltedOAEPBlindBody B a pk y)).run []
    return extractOAEPPreimage (fwd pk) a pk y log

end Bodies

section Experiments

variable {Salt PK State Req : Type} {k0 mLen k1 : ℕ} [Fintype Salt] [Nonempty Salt]

/-- Single-challenge real OAEP experiment selecting the encrypted message via `sel req`. -/
@[expose] public noncomputable def saltedOAEPRealSelExperiment
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let r ← ProbOracleComp.sample ($ᵗ BitString k0)
  saltedOAEPRealBody f sel B a pk r

/-- Single-challenge real OAEP encryption experiment for IND$-CPA. -/
@[expose] public noncomputable def saltedOAEPRealExperiment
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (B : SaltedOAEPOnline Salt PK State (BitString mLen) k0 mLen k1) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool :=
  saltedOAEPRealSelExperiment pkGen f id B

/-- Single-challenge left-vs-right IND-CPA experiment for salted OAEP (`false` left, `true` right).
-/
@[expose] public noncomputable def saltedOAEPLRExperiment
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (side : Bool)
    (B : SaltedOAEPOnline Salt PK State (BitString mLen × BitString mLen) k0 mLen k1) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool :=
  saltedOAEPRealSelExperiment pkGen f (fun p => if side then p.2 else p.1) B

/-- Single-challenge uniform-ciphertext (ideal) experiment drawing `y` uniformly from
`BitString k0 x BitString (mLen + k1)`. -/
@[expose] public noncomputable def saltedOAEPUniformExperiment
    (pkGen : ProbComp PK) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let y ← ProbOracleComp.sample ($ᵗ (BitString k0 × BitString (mLen + k1)))
  saltedOAEPBlindBody B a pk y

omit [Fintype Salt] [Nonempty Salt] in
/-- Standard one-wayness inversion experiment against a keyed forward map `fwd : PK -> X -> X`
for any oracle-aided inverter `I`: samples `pk <- pkGen` and uniform `x <- X`, runs
`I (pk, fwd pk x)`, and accepts iff `I` outputs `some x'` with `fwd pk x' = fwd pk x`. -/
@[expose] public noncomputable def saltedOAEPOwfInvertExperiment {D Out X : Type}
    [Fintype X] [Nonempty X] [DecidableEq X]
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (I : PK × X → ProbOracleComp (fun _ : D => Out) (Option X)) :
    ProbOracleComp (fun _ : D => Out) Bool := do
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  match ← I (pk, fwd pk x) with
  | some x' => pure (decide (fwd pk x' = fwd pk x))
  | none => pure false

section Games

variable [DecidableEq Salt] [Fintype PK] [DecidableEq PK]

/-- The `AI-ROM` real encryption game for salted two-round OAEP. -/
@[expose] public noncomputable def saltedOAEPRealGame {S : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (A : SaltedOAEPAdversary Salt PK State (BitString mLen) k0 mLen k1 S) : Game :=
  airomGame (saltedOAEPRealExperiment pkGen f) A

/-- The `AI-ROM` left-vs-right IND-CPA game (`false` left, `true` right) for salted OAEP. -/
@[expose] public noncomputable def saltedOAEPLRGame {S : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (side : Bool)
    (A : SaltedOAEPAdversary Salt PK State (BitString mLen × BitString mLen) k0 mLen k1 S) :
    Game :=
  airomGame (saltedOAEPLRExperiment pkGen f side) A

/-- The `AI-ROM` uniform-ciphertext (ideal) game for salted two-round OAEP. -/
@[expose] public noncomputable def saltedOAEPUniformGame {S : ℕ}
    (pkGen : ProbComp PK) (A : SaltedOAEPAdversary Salt PK State Req k0 mLen k1 S) : Game :=
  airomGame (saltedOAEPUniformExperiment pkGen) A

/-- The `BF-ROM` one-wayness inversion game running `saltedOAEPOwfInvertExperiment` against the
explicit trapdoor-free OWF inverter reduction `saltedOAEPInverter fwd B` under the
`P`-bit-fixing oracle `O`. Carries no adversary efficiency class or inverter efficiency witness
(only the query bound `isQueryBounded_saltedOAEPInverter`), so bounding it directly is a reduction
step rather than a standalone computational OWF hardness assumption. -/
@[expose] public noncomputable def saltedOAEPOwfInvertGame {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) : Game :=
  bfromGame O (saltedOAEPOwfInvertExperiment pkGen fwd) (saltedOAEPInverter fwd B)

/-- The pure-ROM one-wayness inversion game running `saltedOAEPOwfInvertExperiment` against the
explicit trapdoor-free OWF inverter reduction `saltedOAEPInverter fwd B` under `uniformOracle`.
Carries no adversary efficiency class or inverter efficiency witness (only the query bound
`isQueryBounded_saltedOAEPInverter`), so bounding it directly is a reduction step rather than a
standalone computational OWF hardness assumption. -/
@[expose] public noncomputable def saltedOAEPRomOwfInvertGame
    (pkGen : ProbComp PK)
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) : Game :=
  evalAgainstOracle (uniformOracle _ _)
    (saltedOAEPOwfInvertExperiment pkGen fwd (saltedOAEPInverter fwd B))

/-- On an empty `BitFixingOracle`, `saltedOAEPOwfInvertGame` equals `saltedOAEPRomOwfInvertGame`.
-/
public theorem saltedOAEPOwfInvertGame_empty {P : ℕ}
    (v : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (pkGen : ProbComp PK)
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    saltedOAEPOwfInvertGame (⟨∅, Nat.zero_le P, v⟩ : BitFixingOracle _ _ P) pkGen fwd B =
      saltedOAEPRomOwfInvertGame pkGen fwd B := by
  simp [saltedOAEPOwfInvertGame, saltedOAEPRomOwfInvertGame, bfromGame,
    BitFixingOracle.toPMF_empty_eq_uniformOracle]

end Games

/-! ### Query Bounds -/

omit [Fintype Salt] [Nonempty Salt] in
private theorem isQueryBounded_stage2 {T : ℕ}
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (pk : PK) (st : State) (ct : BitString k0 × BitString (mLen + k1)) :
    (saltedOAEPStage2 B a pk st ct).IsQueryBounded T := by
  refine ((hB _).bind (m := 0) fun r => ?_).mono (by omega)
  cases r with
  | inl p => exact .pure _ 0
  | inr b => exact .pure _ 0

omit [Fintype Salt] [Nonempty Salt] in
/-- `saltedOAEPBlindBody` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedOAEPBlindBody {T : ℕ}
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (pk : PK) (y : BitString k0 × BitString (mLen + k1)) :
    (saltedOAEPBlindBody B a pk y).IsQueryBounded (2 * T) := by
  refine ((hB _).bind (m := T) fun r => ?_).mono (by omega)
  cases r with
  | inr b => exact .pure b T
  | inl p => exact isQueryBounded_stage2 hB a pk p.2 y

/-- `saltedOAEPRealSelExperiment` lifts a per-stage `T`-query adversary to `2 * T + 2` queries. -/
public theorem isQueryBounded_saltedOAEPRealSelExperiment {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedOAEPRealSelExperiment pkGen f sel B).IsQueryBounded (2 * T + 2) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind
    fun pk => (IsQueryBounded.sample ($ᵗ BitString k0)).bind fun r =>
      (hB ⟨a, pk, none⟩).bind (m := 1 + (1 + T)) fun resp => ?_).mono (by omega)
  cases resp with
  | inr b => exact .pure b (1 + (1 + T))
  | inl p =>
    exact (IsQueryBounded.query
        (spec := fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
        (a, Sum.inl (pk, r))).bind fun gVal =>
      (IsQueryBounded.query
        (spec := fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
        (a, Sum.inr (pk, saltedOAEPPad (k1 := k1) (sel p.1) + gVal.gOut))).bind
        fun hVal => isQueryBounded_stage2 hB a pk p.2
          (f pk (r + hVal.hOut, saltedOAEPPad (k1 := k1) (sel p.1) + gVal.gOut))

/-- `saltedOAEPRealExperiment` lifts a per-stage `T`-query adversary to `2 * T + 2` queries. -/
public theorem isQueryBounded_saltedOAEPRealExperiment {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedOAEPRealExperiment pkGen f B).IsQueryBounded (2 * T + 2) :=
  isQueryBounded_saltedOAEPRealSelExperiment (Salt := Salt) (PK := PK) (State := State)
    (Req := BitString mLen) pkGen f id hB

/-- `saltedOAEPLRExperiment` lifts a per-stage `T`-query adversary to `2 * T + 2` queries. -/
public theorem isQueryBounded_saltedOAEPLRExperiment {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (side : Bool)
    {B : SaltedOAEPOnline Salt PK State (BitString mLen × BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedOAEPLRExperiment pkGen f side B).IsQueryBounded (2 * T + 2) := by
  unfold saltedOAEPLRExperiment
  exact isQueryBounded_saltedOAEPRealSelExperiment (Salt := Salt) (PK := PK) (State := State)
    (Req := BitString mLen × BitString mLen) pkGen f (fun p => if side then p.2 else p.1) hB

/-- `saltedOAEPUniformExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedOAEPUniformExperiment {T : ℕ}
    (pkGen : ProbComp PK) {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedOAEPUniformExperiment pkGen B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ (BitString k0 × BitString (mLen + k1)))).bind fun y =>
      isQueryBounded_saltedOAEPBlindBody hB a pk y).mono (by omega)

/-- **Inverter Query Bound.** `saltedOAEPInverter fwd B` makes at most `2 * T` random-oracle
queries on every challenge input `(pk, y)` whenever `B` makes at most `T` queries per stage. -/
public theorem isQueryBounded_saltedOAEPInverter [DecidableEq Salt] [DecidableEq PK] {T : ℕ}
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T)
    (c : PK × (BitString k0 × BitString (mLen + k1))) :
    (saltedOAEPInverter fwd B c).IsQueryBounded (2 * T) := by
  rcases c with ⟨pk, y⟩
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
      (isQueryBounded_saltedOAEPBlindBody hB a pk y) []).bind fun _ => .pure _ 0).mono (by omega)

omit [Fintype Salt] [Nonempty Salt] in
/-- `saltedOAEPOwfInvertExperiment` preserves the query budget `Q` of the inverter `I`. -/
public theorem isQueryBounded_saltedOAEPOwfInvertExperiment {D Out X : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {Q : ℕ}
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    {I : PK × X → ProbOracleComp (fun _ : D => Out) (Option X)}
    (hI : ∀ c, (I c).IsQueryBounded Q) :
    (saltedOAEPOwfInvertExperiment pkGen fwd I).IsQueryBounded Q := by
  refine ((IsQueryBounded.sample pkGen).bind fun pk => (IsQueryBounded.sample ($ᵗ X)).bind
    fun x => (hI (pk, fwd pk x)).bind (m := 0) fun res => ?_).mono (by omega)
  cases res with
  | none => exact .pure _ 0
  | some y => exact .pure _ 0

end Experiments

end Cslib.Crypto.AIROM
