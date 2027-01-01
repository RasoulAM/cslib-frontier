/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordExecCut
public import CslibFrontier.Crypto.Protocols.UC.PPT.JointStateExecCut
public import CslibFrontier.Crypto.Protocols.UC.PPT.QueryReindex
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared-key fixed-`m` joint-state `fMultiSyncSigWord` subroutine

Packs `Fin m × { sid < cap κ }` bijectively onto `{ sid < m * cap κ }` via
`jucPackSid m j k = ⟨j.val + m * k.sid, k.sender⟩` (inverse `jucUnpackSid m`) so that a single
`multiSyncSigProtocol S n rounds (fun κ => m * cap κ) msgCap` instance — sharing one `n`-party
honest signing key table over `fMultiSyncNet` — realizes
`(DolevStrong.fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)` at
`Computational.Profile.execCut` under `WordSignatureScheme.EUFCMA`, with **no `m` or `cap` loss
factor** in the concrete `(n - C.card)` EUF-CMA reduction.

## Model boundary (`#6043`, `#10521`, `#1212`, `#5293`)

Fixed `m ≥ 1`, `n ≥ 1`, `rounds : ℕ`, static corruptions `C : Finset (Fin n)`, pull-only word-port
UC model over `fMultiSyncNet` (per-session round-`0` rogue-key-capable PKI). `Witness` and
`EmulatesOn` restrict general adversaries to `SteadyAdversaryAdmissible` and environments to
`HasPolyRequestCost`; the `ProtocolCap`, `0`-error endpoint, and concrete EUF-CMA advantage bounds
require neither `SteadyAdversaryAdmissible` nor `S.EUFCMA` (and `ProtocolCap` / concrete advantage
also require no computability hypothesis on `cap` or `msgCap`). No equivalence with interactive
Turing machine UC [CanettiRabin2003] or [Canetti2020] is claimed.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729 (§3: background context; independent formulation here).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), 2020.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (lookup_upsertAssoc)
open DolevStrong
  (MultiSyncSigIn MultiSyncSigBackQ MultiSyncSigWordState multiSyncSigInPort multiSyncSigPartyPort
    multiSyncSigBackPort multiSyncSigIdealNetPort fMultiSyncSigWord syncSigInFits syncSigBackQFits)
open scoped NNReal

/-! ### 1. Exact session-packing bijection and word ports -/

/-- Pack an outer sub-session index `j : Fin m` and an inner `MultiBCSid n` key `k` into a single
`MultiBCSid n` via `j.val + m * k.sid`. -/
@[expose] def jucPackSid {n : ℕ} (m : ℕ) (j : Fin m) (k : MultiBCSid n) : MultiBCSid n :=
  ⟨j.val + m * k.sid, k.sender⟩

/-- Unpack a `MultiBCSid n` key modulo `m ≥ 1` into `(j : Fin m, k : MultiBCSid n)`. -/
@[expose] def jucUnpackSid {n : ℕ} (m : ℕ) [NeZero m] (k : MultiBCSid n) :
    Fin m × MultiBCSid n :=
  (⟨k.sid % m, Nat.mod_lt _ (NeZero.pos m)⟩, ⟨k.sid / m, k.sender⟩)

/-- `jucUnpackSid m` is a left inverse to `jucPackSid m`. -/
theorem jucUnpackSid_pack {n m : ℕ} [NeZero m] (j : Fin m) (k : MultiBCSid n) :
    jucUnpackSid m (jucPackSid m j k) = (j, k) := by
  have hm : 0 < m := NeZero.pos m
  refine Prod.ext (Fin.ext ?_) (MultiBCSid.ext ?_ rfl)
  · dsimp only [jucUnpackSid, jucPackSid]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  · dsimp only [jucUnpackSid, jucPackSid]
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

/-- `jucPackSid m` is a left inverse to `jucUnpackSid m`. -/
theorem jucPackSid_unpack {n m : ℕ} [NeZero m] (k : MultiBCSid n) :
    let p := jucUnpackSid m k
    jucPackSid m p.1 p.2 = k := by
  refine MultiBCSid.ext ?_ rfl
  dsimp only [jucPackSid, jucUnpackSid]
  rw [Nat.mod_add_div]

/-- `jucPackSid m` is jointly injective. -/
theorem jucPackSid_injective {n m : ℕ} {j₁ j₂ : Fin m} {k₁ k₂ : MultiBCSid n}
    (h : jucPackSid m j₁ k₁ = jucPackSid m j₂ k₂) : j₁ = j₂ ∧ k₁ = k₂ := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hu := congrArg (jucUnpackSid m) h
  rw [jucUnpackSid_pack, jucUnpackSid_pack] at hu
  exact Prod.mk.inj hu

/-- `jucPackSid m j k` stays below `m * c` if and only if `k.sid < c`. -/
theorem jucPackSid_sid_lt_iff {n m c : ℕ} (j : Fin m) (k : MultiBCSid n) :
    (jucPackSid m j k).sid < m * c ↔ k.sid < c := by
  dsimp only [jucPackSid]
  have hj := j.isLt
  constructor
  · intro h
    by_contra hge
    have hle : c ≤ k.sid := Nat.le_of_not_lt hge
    have hmul : m * c ≤ m * k.sid := Nat.mul_le_mul_left m hle
    omega
  · intro h
    have hmul : m * (k.sid + 1) ≤ m * c := Nat.mul_le_mul_left m h
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- Pack a `SubSessionInput (Fin m) (MultiSyncSigIn n)` into `MultiSyncSigIn n`. -/
@[expose] def jucPackMultiIn {n : ℕ} (m : ℕ) :
    SubSessionInput (Fin m) (MultiSyncSigIn n) → MultiSyncSigIn n
  | ⟨j, (k, x)⟩ => (jucPackSid m j k, x)

/-- Pack a `SubSessionBackdoor (Fin m) (MultiSyncSigBackQ n)` into `MultiSyncSigBackQ n`. -/
@[expose] def jucPackMultiBackQ {n : ℕ} (m : ℕ) :
    SubSessionBackdoor (Fin m) (MultiSyncSigBackQ n) → MultiSyncSigBackQ n
  | ⟨j, (k, bq)⟩ => (jucPackSid m j k, bq)

/-- Pack a `SubSessionBackdoor (Fin m) (MultiSyncSigFullNetQ n)` into `MultiSyncSigFullNetQ n`. -/
@[expose] def jucPackMultiNetQ {n : ℕ} (m : ℕ) :
    SubSessionBackdoor (Fin m) (MultiSyncSigFullNetQ n) → MultiSyncSigFullNetQ n
  | ⟨j, nq⟩ =>
    let p := multiSyncSigFullNetQEquiv n nq
    (multiSyncSigFullNetQEquiv n).symm (jucPackSid m j p.1, p.2)

/-- Unrouted real network query type of `jucMultiSyncSigProtocol`. -/
abbrev JucMultiSyncSigNetQ (m n : ℕ) : Type := SubSessionBackdoor (Fin m) (MultiSyncSigFullNetQ n)

/-- Statically routed real network query type of `jucMultiSyncSigProtocol`. -/
abbrev JucMultiSyncSigRealQ (m n : ℕ) : Type :=
  RoutedNetQ n (SubSessionInput (Fin m) (MultiSyncSigIn n)) (JucMultiSyncSigNetQ m n)

/-- Statically routed ideal network query type of `(fMultiSyncSigWord ...).multiSession (Fin m)`. -/
abbrev JucMultiSyncSigIdealQ (m n : ℕ) : Type :=
  RoutedNetQ n (SubSessionInput (Fin m) (MultiSyncSigIn n))
    (SubSessionBackdoor (Fin m) (MultiSyncSigBackQ n))

/-- Execution adversary type for `jucMultiSyncSigProtocol`. -/
abbrev JucMultiSyncSigAdv (m n : ℕ) (Q R : Type) : Type 1 :=
  ExecAdversary n (SubSessionInput (Fin m) (MultiSyncSigIn n)) (SyncSigOut n (List Bool))
    (JucMultiSyncSigNetQ m n) (SyncSigFullNetR n) Q R

/-- Environment type for `jucMultiSyncSigProtocol` and its multi-session ideal target. -/
abbrev JucMultiSyncSigEnv (m n : ℕ) (Q R : Type) : Type :=
  Environment n (SubSessionInput (Fin m) (MultiSyncSigIn n)) (SyncSigOut n (List Bool)) Q R

/-- Pack a routed real network query of `jucMultiSyncSigProtocol` into `MultiSyncSigRealQ n`. -/
@[expose] def jucPackMultiRealQ {n : ℕ} (m : ℕ) :
    JucMultiSyncSigRealQ m n → MultiSyncSigRealQ n :=
  Sum.map (Prod.map id (jucPackMultiIn m)) (jucPackMultiNetQ m)

/-- Pack a routed ideal network query into `MultiSyncSigIdealQ n`. -/
@[expose] def jucPackMultiIdealQ {n : ℕ} (m : ℕ) :
    JucMultiSyncSigIdealQ m n → MultiSyncSigIdealQ n :=
  Sum.map (Prod.map id (jucPackMultiIn m)) (jucPackMultiBackQ m)

/-- Unpack a routed ideal network query from `MultiSyncSigIdealQ n`. -/
@[expose] def jucUnpackMultiIdealQ {n : ℕ} (m : ℕ) [NeZero m] :
    MultiSyncSigIdealQ n → JucMultiSyncSigIdealQ m n
  | .inl (i, (k, x)) =>
    let p := jucUnpackSid m k
    .inl (i, ⟨p.1, (p.2, x)⟩)
  | .inr (k, bq) =>
    let p := jucUnpackSid m k
    .inr ⟨p.1, (p.2, bq)⟩

/-- Canonical `n`-party word port for `jucMultiSyncSigProtocol` and
`(fMultiSyncSigWord ...).multiSession (Fin m)`. -/
abbrev jucMultiSyncSigPartyPort (m n : ℕ) [NeZero m] [NeZero n] :
    WordPort (Fin n × SubSessionInput (Fin m) (MultiSyncSigIn n))
      (Option (SyncSigOut n (List Bool))) :=
  jointSubPartyPort m n (multiSyncSigInPort n)

/-- Canonical backdoor word port for `(fMultiSyncSigWord ...).multiSession (Fin m)`. -/
abbrev jucMultiSyncSigBackPort (m n : ℕ) [NeZero m] [NeZero n] :
    WordPort (SubSessionBackdoor (Fin m) (MultiSyncSigBackQ n)) (SyncSigBackR n (List Bool)) :=
  jointSubBackPort m (multiSyncSigBackPort n)

/-- Canonical unrouted real network word port for `jucMultiSyncSigProtocol`. -/
abbrev jucMultiSyncSigNetPort (m n : ℕ) [NeZero m] [NeZero n] :
    WordPort (JucMultiSyncSigNetQ m n) (SyncSigFullNetR n) :=
  jointSubBackPort m (multiSyncSigFullNetPort n)

/-- Canonical statically routed real network word port for `jucMultiSyncSigProtocol`. -/
abbrev jucMultiSyncSigRealNetPort (m n : ℕ) [NeZero m] [NeZero n] :
    WordPort (JucMultiSyncSigRealQ m n) (SyncSigRealR n) :=
  WordPort.sum (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigNetPort m n)

/-- Canonical statically routed ideal network word port for
`(fMultiSyncSigWord ...).multiSession (Fin m)`. -/
abbrev jucMultiSyncSigIdealNetPort (m n : ℕ) [NeZero m] [NeZero n] :
    WordPort (JucMultiSyncSigIdealQ m n) (SyncSigIdealR n) :=
  WordPort.sum (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigBackPort m n)

/-! ### 2. Shared-key subroutine protocol, simulator, and lifted environment -/

/-- Library construction (no cited definition): fixed-`m` shared-key joint-state protocol realizing
`(DolevStrong.fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)` over `fMultiSyncNet`.
All `m * cap κ` sub-sessions share one `n`-party honest signing key table sampled by
`multiSyncSigProtocol S n rounds (fun κ => m * cap κ) msgCap`. -/
@[expose] def jucMultiSyncSigProtocol (S : WordSignatureScheme) (m n rounds : ℕ)
    (cap msgCap : ℕ → ℕ) :
    Protocol n (SubSessionInput (Fin m) (MultiSyncSigIn n)) (SyncSigOut n (List Bool))
      (JucMultiSyncSigNetQ m n) (SyncSigFullNetR n) :=
  reindexProto (jucPackMultiIn m) (jucPackMultiNetQ m)
    (multiSyncSigProtocol S n rounds (fun κ => m * cap κ) msgCap)

/-- Straight-line lazy-signing dummy-adversary simulator for `jucMultiSyncSigProtocol` targeting
`(DolevStrong.fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)` (independent of
`msgCap`). -/
@[expose] def jucMultiSyncSigSim (S : WordSignatureScheme) (m n rounds : ℕ) [NeZero m]
    (cap : ℕ → ℕ) :
    ExecAdversary n (SubSessionInput (Fin m) (MultiSyncSigIn n)) (SyncSigOut n (List Bool))
      (SubSessionBackdoor (Fin m) (MultiSyncSigBackQ n)) (SyncSigBackR n (List Bool))
      (JucMultiSyncSigRealQ m n) (SyncSigRealR n) :=
  reindexSim (jucPackMultiRealQ m) (jucUnpackMultiIdealQ m)
    (multiSyncSigSim S n rounds (fun κ => m * cap κ))

/-- Environment lifting `Z` from the `jucMultiSyncSigProtocol` interface onto
`multiSyncSigProtocol`. -/
@[expose] def jucMultiSyncSigLiftEnv {n : ℕ} (m : ℕ)
    (Z : Environment n (SubSessionInput (Fin m) (MultiSyncSigIn n)) (SyncSigOut n (List Bool))
      (JucMultiSyncSigRealQ m n) (SyncSigRealR n)) :
    Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n) :=
  liftEnv (jucPackMultiIn m) (jucPackMultiRealQ m) Z

/-- Simulator- and parameter-independent execution-capped source profile for
`jucMultiSyncSigProtocol`. -/
@[expose] def jucMultiSyncSigSubSource (m n : ℕ) [NeZero m] [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (SubSessionInput (Fin m) (MultiSyncSigIn n))
      (SyncSigOut n (List Bool)) (JucMultiSyncSigNetQ m n) (SyncSigFullNetR n) Q R where
  network := jucMultiSyncSigRealNetPort m n
  adversary A := SteadyAdversaryAdmissible (jucMultiSyncSigRealNetPort m n) control A
  tester _ _ Z := HasPolyRequestCost (jucMultiSyncSigPartyPort m n) control Z

/-- `Profile.execCut`-hardened ideal target profile for
`(DolevStrong.fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)`. -/
@[expose] def jucMultiSyncSigSubTarget (m n rounds : ℕ) [NeZero m] [NeZero n]
    (cap msgCap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SubSessionInput (Fin m) (MultiSyncSigIn n))
      (SyncSigOut n (List Bool)) (SubSessionBackdoor (Fin m) (MultiSyncSigBackQ n))
      (SyncSigBackR n (List Bool)) Q R :=
  Computational.Profile.execCut (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigBackPort m n) control
    ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol

/-- `dummyAdversary` is eligible for `jucMultiSyncSigSubSource` over `jucMultiSyncSigRealNetPort`.
-/
theorem jucMultiSyncSigSubSource_eligible_dummy (m n : ℕ) [NeZero m] [NeZero n] :
    (jucMultiSyncSigSubSource m n (jucMultiSyncSigRealNetPort m n)).Eligible
      (jucMultiSyncSigRealNetPort m n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### 3. Polytime computability and length bounds of packing maps -/

section PolyPack

private theorem length_jucPackSid_le {m n : ℕ} (j : Fin m) (k : MultiBCSid n) :
    (encMultiBCSid n (jucPackSid m j k)).length ≤ (encMultiBCSid n k).length + 4 * m + 2 := by
  have h1 := length_encNat_add_le_add j.val (m * k.sid)
  have h2 := length_encNat_mul_le m k.sid
  have h3 := length_encNat_le_self j.val
  have h4 := length_encNat_le_self m
  have hj := j.isLt
  change (encProd encNat (encFinEnum (Fin n)) (j.val + m * k.sid, k.sender)).length ≤
    (encProd encNat (encFinEnum (Fin n)) (k.sid, k.sender)).length + 4 * m + 2
  enc_len

private theorem length_jucPackMultiIn_le {m n : ℕ} [NeZero m] [NeZero n]
    (i : Fin n) (x : SubSessionInput (Fin m) (MultiSyncSigIn n)) :
    ((multiSyncSigPartyPort n).query (i, jucPackMultiIn m x)).length + 1 ≤
      (((jucMultiSyncSigPartyPort m n).query (i, x)).length + 1) * (8 * m + 5) := by
  rcases x with ⟨j, ⟨k, y⟩⟩
  have hk := length_jucPackSid_le j k
  have hL : ((multiSyncSigPartyPort n).query (i, (jucPackSid m j k, y))).length ≤
      ((jucMultiSyncSigPartyPort m n).query (i, ⟨j, (k, y)⟩)).length + 8 * m + 4 := by
    change (encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n) (syncSigInPort n).query)
        (i, (jucPackSid m j k, y))).length ≤
      (encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin m))
        (encProd (encMultiBCSid n) (syncSigInPort n).query)) (i, (j, (k, y)))).length + 8 * m + 4
    enc_len
  dsimp only [jucPackMultiIn]
  nlinarith

private theorem length_jucPackMultiNetQ_le {m n : ℕ} [NeZero m] [NeZero n]
    (q : JucMultiSyncSigNetQ m n) :
    ((multiSyncSigFullNetPort n).query (jucPackMultiNetQ m q)).length ≤
      ((jucMultiSyncSigNetPort m n).query q).length + 8 * m + 4 := by
  rcases q with ⟨j, ⟨k, pq⟩ | ⟨i, k, x⟩ | ⟨k, bq⟩⟩
  · have hk := length_jucPackSid_le j k
    change (encProd (encMultiBCSid n) (syncSigProtoNetPort n).query (jucPackSid m j k, pq)).length
        + 1 ≤
      (encProd (encFinEnum (Fin m)) (encSum (encProd (encMultiBCSid n)
        (syncSigProtoNetPort n).query) _) (j, .inl (k, pq))).length + 8 * m + 4
    enc_len
  · have hk := length_jucPackSid_le j k
    change (encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n) (syncNetInPort n).query)
        (i, (jucPackSid m j k, x))).length + 2 ≤
      (encProd (encFinEnum (Fin m)) (encSum _ (encSum (encProd (encFinEnum (Fin n))
        (encProd (encMultiBCSid n) (syncNetInPort n).query)) _))
        (j, .inr (.inl (i, (k, x))))).length + 8 * m + 4
    enc_len
  · have hk := length_jucPackSid_le j k
    change (encProd (encMultiBCSid n) (syncNetBackPort n).query (jucPackSid m j k, bq)).length
        + 2 ≤
      (encProd (encFinEnum (Fin m)) (encSum _ (encSum _ (encProd (encMultiBCSid n)
        (syncNetBackPort n).query))) (j, .inr (.inr (k, bq)))).length + 8 * m + 4
    enc_len

private theorem length_jucPackMultiRealQ_le {m n : ℕ} [NeZero m] [NeZero n]
    (q : JucMultiSyncSigRealQ m n) :
    ((multiSyncSigRealNetPort n).query (jucPackMultiRealQ m q)).length + 1 ≤
      (((jucMultiSyncSigRealNetPort m n).query q).length + 1) * (8 * m + 5) := by
  rcases q with ⟨i, x⟩ | nq
  · have h := length_jucPackMultiIn_le i x
    change ((multiSyncSigPartyPort n).query (i, jucPackMultiIn m x)).length + 1 + 1 ≤
      (((jucMultiSyncSigPartyPort m n).query (i, x)).length + 1 + 1) * (8 * m + 5)
    nlinarith
  · have h := length_jucPackMultiNetQ_le nq
    change ((multiSyncSigFullNetPort n).query (jucPackMultiNetQ m nq)).length + 1 + 1 ≤
      (((jucMultiSyncSigNetPort m n).query nq).length + 1 + 1) * (8 * m + 5)
    nlinarith

private theorem length_jucUnpackMultiIdealQ_le {m n : ℕ} [NeZero m] [NeZero n]
    (q : MultiSyncSigIdealQ n) :
    ((jucMultiSyncSigIdealNetPort m n).query (jucUnpackMultiIdealQ m q)).length ≤
      ((multiSyncSigIdealNetPort n).query q).length + 2 * m + 2 := by
  have hdiv : ∀ s : ℕ, (encNat (s / m)).length ≤ (encNat s).length := fun s => by
    simp only [length_encNat_eq_size]
    exact Nat.size_le_size (Nat.div_le_self s m)
  have hk' : ∀ k : MultiBCSid n,
      (encMultiBCSid n ⟨k.sid / m, k.sender⟩).length ≤ (encMultiBCSid n k).length := fun k => by
    have hd := hdiv k.sid
    change (encProd encNat (encFinEnum (Fin n)) (k.sid / m, k.sender)).length ≤
      (encProd encNat (encFinEnum (Fin n)) (k.sid, k.sender)).length
    enc_len
  rcases q with ⟨i, ⟨k, x⟩⟩ | ⟨k, bq⟩
  · have hd := hk' k
    have hlt := Nat.mod_lt k.sid (NeZero.pos m)
    have hmod : (encFinEnum (Fin m) ⟨k.sid % m, hlt⟩).length < m := by
      simp [encFinEnum_fin_apply, hlt]
    change (encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin m))
        (encProd (encMultiBCSid n) (syncSigInPort n).query))
        (i, (⟨k.sid % m, hlt⟩, (⟨k.sid / m, k.sender⟩, x)))).length + 1 ≤
      (encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n) (syncSigInPort n).query)
        (i, (k, x))).length + 1 + 2 * m + 2
    enc_len
  · have hd := hk' k
    have hlt := Nat.mod_lt k.sid (NeZero.pos m)
    have hmod : (encFinEnum (Fin m) ⟨k.sid % m, hlt⟩).length < m := by
      simp [encFinEnum_fin_apply, hlt]
    change (encProd (encFinEnum (Fin m))
        (encProd (encMultiBCSid n) (syncSigBackPort n).query)
        (⟨k.sid % m, hlt⟩, (⟨k.sid / m, k.sender⟩, bq))).length + 1 ≤
      (encProd (encMultiBCSid n) (syncSigBackPort n).query (k, bq)).length + 1 + 2 * m + 2
    enc_len

private theorem cpt_jucPackSid (m n : ℕ) :
    ComputableInPolyTime (fun p : Fin m × MultiBCSid n => jucPackSid m p.1 p.2)
      (encProd (encFinEnum (Fin m)) (encMultiBCSid n)) (encMultiBCSid n) := by
  have hj : ComputableInPolyTime (fun j : Fin m => j.val) (encFinEnum (Fin m)) encNat :=
    .of_finite _
  have hsid := computable_multiBCSid_sid (ComputableInPolyTime.snd
    (encFinEnum (Fin m)) (encMultiBCSid n))
  have hsnd := computable_multiBCSid_sender (ComputableInPolyTime.snd
    (encFinEnum (Fin m)) (encMultiBCSid n))
  have hnum := ComputableInPolyTime.binary_add' (hj.comp (.fst _ _))
    (ComputableInPolyTime.binary_mul' (.const m) hsid)
  exact (hnum.prod hsnd).of_enc_eq fun _ => rfl

private theorem cpt_jucUnpackSid (m n : ℕ) [NeZero m] :
    ComputableInPolyTime (jucUnpackSid (n := n) m) (encMultiBCSid n)
      (encProd (encFinEnum (Fin m)) (encMultiBCSid n)) := by
  have hsid := computable_multiBCSid_sid (ComputableInPolyTime.id' (encIn := encMultiBCSid n))
  have hsnd := computable_multiBCSid_sender (ComputableInPolyTime.id' (encIn := encMultiBCSid n))
  have hmodU := ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_mod' hsid (.const m)) (.const m)
    fun _ => (Nat.mod_lt _ (NeZero.pos m)).le
  have hmodF : ComputableInPolyTime (fun k : MultiBCSid n =>
      (⟨k.sid % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m))
      (encMultiBCSid n) (encFinEnum (Fin m)) :=
    hmodU.of_enc_eq fun _ => encFinEnum_fin_apply _
  have hdiv := ComputableInPolyTime.binary_div' hsid (.const m)
  exact hmodF.prod ((hdiv.prod hsnd).of_enc_eq fun _ => rfl)

private theorem cpt_jucPackMultiIn (m n : ℕ) [NeZero m] [NeZero n] :
    ComputableInPolyTime (jucPackMultiIn (n := n) m)
      (subSessionInputPort (WordPort.finDecoder m) (multiSyncSigInPort n)).query
      (multiSyncSigInPort n).query := by
  have hp := cpt_jucPackSid m n
  let e := encProd (encFinEnum (Fin m)) (encProd (encMultiBCSid n) (syncSigInPort n).query)
  have hf : ComputableInPolyTime (fun x : SubSessionInput (Fin m) (MultiSyncSigIn n) =>
      (x.ssid, x.input)) (subSessionInputPort (WordPort.finDecoder m)
        (multiSyncSigInPort n)).query e := .of_eq fun _ => rfl
  refine ((hp.comp (hf.fst'.prod hf.snd'.fst')).prod hf.snd'.snd').of_enc_eq fun _ => rfl

private theorem cpt_jucPackMultiParty (m n : ℕ) [NeZero m] [NeZero n] :
    ComputableInPolyTime (fun x : Fin n × SubSessionInput (Fin m) (MultiSyncSigIn n) =>
        (x.1, jucPackMultiIn m x.2))
      (jucMultiSyncSigPartyPort m n).query (multiSyncSigPartyPort n).query :=
  ((ComputableInPolyTime.fst _ _).prod ((cpt_jucPackMultiIn m n).comp (.snd _ _))).of_enc_eq
    fun _ => rfl

private theorem cpt_multiSyncSigFullNetQEquiv_symm (n : ℕ) [NeZero n] :
    ComputableInPolyTime (multiSyncSigFullNetQEquiv n).symm
      (encProd (encMultiBCSid n) (syncSigFullNetPort n).query)
      (multiSyncSigFullNetPort n).query := by
  let eK := encMultiBCSid n
  have hL : ComputableInPolyTime
      (fun p : MultiBCSid n × SyncSigNetQ n => (Sum.inl (p.1, p.2) : MultiSyncSigFullNetQ n))
      (encProd eK (syncSigProtoNetPort n).query) (multiSyncSigFullNetPort n).query :=
    ComputableInPolyTime.sumInl _ _
  have hRL : ComputableInPolyTime
      (fun p : MultiBCSid n × (Fin n × SyncNetIn (SyncSignedChain n)) =>
        let (k, (i, x)) := p
        (Sum.inl (i, (k, x)) : RoutedNetQ n (MultiSyncNetIn n (SyncSignedChain n))
          (MultiSyncNetBackQ n (SyncSignedChain n))))
      (encProd eK (encProd (encFinEnum (Fin n)) (syncNetInPort n).query))
      (WordPort.sum (multiSyncNetPartyPort n) (multiSyncNetBackPort n)).query := by
    have hs := ComputableInPolyTime.snd eK (encProd (encFinEnum (Fin n)) (syncNetInPort n).query)
    have hf := ComputableInPolyTime.fst eK (encProd (encFinEnum (Fin n)) (syncNetInPort n).query)
    exact (ComputableInPolyTime.sumInl _ _).comp
      ((hs.fst'.prod (hf.prod hs.snd')).of_enc_eq fun p => by
        let (_, (_, _)) := p
        rfl)
  have hRR : ComputableInPolyTime
      (fun p : MultiBCSid n × SyncNetBackQ n (SyncSignedChain n) =>
        (Sum.inr (p.1, p.2) : RoutedNetQ n (MultiSyncNetIn n (SyncSignedChain n))
          (MultiSyncNetBackQ n (SyncSignedChain n))))
      (encProd eK (syncNetBackPort n).query)
      (WordPort.sum (multiSyncNetPartyPort n) (multiSyncNetBackPort n)).query :=
    ComputableInPolyTime.sumInr _ _
  have hR : ComputableInPolyTime
      (fun p : MultiBCSid n × ((Fin n × SyncNetIn (SyncSignedChain n)) ⊕
          SyncNetBackQ n (SyncSignedChain n)) =>
        (Sum.inr (Sum.elim (fun ix : Fin n × SyncNetIn (SyncSignedChain n) =>
          Sum.inl (ix.1, (p.1, ix.2))) (fun bq => Sum.inr (p.1, bq)) p.2) :
          MultiSyncSigFullNetQ n))
      (encProd eK (encSum (encProd (encFinEnum (Fin n)) (syncNetInPort n).query)
        (syncNetBackPort n).query)) (multiSyncSigFullNetPort n).query :=
    (ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumElimSnd
      (left := fun k (ix : Fin n × SyncNetIn (SyncSignedChain n)) => Sum.inl (ix.1, (k, ix.2)))
      (right := fun k bq => Sum.inr (k, bq)) hRL hRR)
  have hAll := ComputableInPolyTime.sumElimSnd
    (left := fun k pq => (Sum.inl (k, pq) : MultiSyncSigFullNetQ n))
    (right := fun k rq => Sum.inr (Sum.elim (fun ix : Fin n × SyncNetIn (SyncSignedChain n) =>
      Sum.inl (ix.1, (k, ix.2))) (fun bq => Sum.inr (k, bq)) rq)) hL hR
  convert hAll using 1
  · funext ⟨_, q⟩
    rcases q with _ | (⟨_, _⟩ | _) <;> rfl
  · rfl

private theorem cpt_jucPackMultiNetQ (m n : ℕ) [NeZero m] [NeZero n] :
    ComputableInPolyTime (jucPackMultiNetQ (n := n) m)
      (jucMultiSyncSigNetPort m n).query (multiSyncSigFullNetPort n).query := by
  let e := encProd (encFinEnum (Fin m)) (multiSyncSigFullNetPort n).query
  have hf : ComputableInPolyTime (fun q : JucMultiSyncSigNetQ m n => (q.ssid, q.query))
      (jucMultiSyncSigNetPort m n).query e := .of_eq fun _ => rfl
  have heq := (computable_multiSyncSigFullNetQEquiv n).comp hf.snd'
  have hpk := (cpt_jucPackSid m n).comp (hf.fst'.prod heq.fst')
  exact (cpt_multiSyncSigFullNetQEquiv_symm n).comp (hpk.prod heq.snd')

private theorem cpt_jucPackMultiRealQ (m n : ℕ) [NeZero m] [NeZero n] :
    ComputableInPolyTime (jucPackMultiRealQ (n := n) m)
      (jucMultiSyncSigRealNetPort m n).query (multiSyncSigRealNetPort n).query := by
  have hL := (ComputableInPolyTime.sumInl (multiSyncSigPartyPort n).query
    (multiSyncSigFullNetPort n).query).comp (cpt_jucPackMultiParty m n)
  have hR := (ComputableInPolyTime.sumInr (multiSyncSigPartyPort n).query
    (multiSyncSigFullNetPort n).query).comp (cpt_jucPackMultiNetQ m n)
  exact (show Sum.elim _ _ = jucPackMultiRealQ (n := n) m from
    funext fun q => by rcases q with _ | _ <;> rfl) ▸ ComputableInPolyTime.sumElim hL hR

private theorem cpt_jucUnpackMultiIdealQ (m n : ℕ) [NeZero m] [NeZero n] :
    ComputableInPolyTime (jucUnpackMultiIdealQ (n := n) m)
      (multiSyncSigIdealNetPort n).query (jucMultiSyncSigIdealNetPort m n).query := by
  have hu := cpt_jucUnpackSid m n
  let eP := encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n) (syncSigInPort n).query)
  have hP := ComputableInPolyTime.id' (encIn := eP)
  have huP := hu.comp hP.snd'.fst'
  have hL : ComputableInPolyTime
      (fun x : Fin n × MultiSyncSigIn n =>
        let (i, (k, y)) := x
        let (j, k') := jucUnpackSid m k
        (Sum.inl (i, ⟨j, (k', y)⟩) : JucMultiSyncSigIdealQ m n))
      (multiSyncSigPartyPort n).query (jucMultiSyncSigIdealNetPort m n).query :=
    (ComputableInPolyTime.sumInl _ _).comp
      ((hP.fst'.prod (huP.fst'.prod (huP.snd'.prod hP.snd'.snd'))).of_enc_eq fun x => by
        let (i, (k, y)) := x
        rfl)
  let eB := encProd (encMultiBCSid n) (syncSigBackPort n).query
  have hB := ComputableInPolyTime.id' (encIn := eB)
  have huB := hu.comp hB.fst'
  have hR : ComputableInPolyTime
      (fun x : MultiSyncSigBackQ n =>
        let (k, bq) := x
        let (j, k') := jucUnpackSid m k
        (Sum.inr ⟨j, (k', bq)⟩ : JucMultiSyncSigIdealQ m n))
      (multiSyncSigBackPort n).query (jucMultiSyncSigIdealNetPort m n).query :=
    (ComputableInPolyTime.sumInr _ _).comp
      ((huB.fst'.prod (huB.snd'.prod hB.snd')).of_enc_eq fun x => by
        let (k, bq) := x
        rfl)
  exact (show Sum.elim _ _ = jucUnpackMultiIdealQ (n := n) m from
    funext fun q => by rcases q with _ | _ <;> rfl) ▸ ComputableInPolyTime.sumElim hL hR

end PolyPack

/-! ### 4. Exact execution identities and bisimulation with `fMultiSyncSigWord.multiSession` -/

/-- `jucPackMultiIdealQ m` is a left inverse to `jucUnpackMultiIdealQ m`. -/
theorem jucPackMultiIdealQ_unpack {m n : ℕ} [NeZero m] (q : MultiSyncSigIdealQ n) :
    jucPackMultiIdealQ m (jucUnpackMultiIdealQ m q) = q := by
  rcases q with ⟨i, ⟨k, x⟩⟩ | ⟨k, bq⟩ <;>
    simp only [jucPackMultiIdealQ, jucUnpackMultiIdealQ]
  · exact congrArg (fun k' => Sum.inl (i, (k', x))) (jucPackSid_unpack k)
  · exact congrArg (fun k' => Sum.inr (k', bq)) (jucPackSid_unpack k)

private structure JucMultiIdealRel (m n κ c mc : ℕ) (C : Finset (Fin n))
    (s : MultiSyncSigWordState n)
    (t : MultiSessionState n (Fin m) (MultiSyncSigWordState n)) : Prop where
  capEq : s.cap = m * c
  msgCapEq : s.msgCap = mc
  corEq : s.corrupt = C
  secEq : t.secParam = κ
  tCorEq : t.corrupted = C
  sessMeta : ∀ j tj, t.sessions j = some tj → tj.cap = c ∧ tj.msgCap = mc ∧ tj.corrupt = C
  getEq : ∀ j k, s.getSession (jucPackSid m j k) =
    match t.sessions j with
    | some tj => tj.getSession k
    | none => { corrupt := C }

private theorem JucMultiIdealRel.slot {m n κ c mc : ℕ} {C : Finset (Fin n)}
    {s : MultiSyncSigWordState n} {t : MultiSessionState n (Fin m) (MultiSyncSigWordState n)}
    (h : JucMultiIdealRel m n κ c mc C s t) (j : Fin m) :
    let tj := (t.sessions j).getD (MultiSyncSigWordState.init c mc C)
    tj.cap = c ∧ tj.msgCap = mc ∧ tj.corrupt = C ∧
      ∀ k, s.getSession (jucPackSid m j k) = tj.getSession k := by
  rcases hj : t.sessions j with _ | tj
  · refine ⟨rfl, rfl, rfl, fun k => ?_⟩
    simpa only [hj, Option.getD_none, MultiSyncSigWordState.getSession, MultiSyncSigWordState.init,
      List.lookup_nil] using h.getEq j k
  · obtain ⟨hc, hm, hcor⟩ := h.sessMeta j tj hj
    exact ⟨hc, hm, hcor, fun k => by simpa only [hj, Option.getD_some] using h.getEq j k⟩

private theorem JucMultiIdealRel.touch {m n κ c mc : ℕ} {C : Finset (Fin n)}
    {s : MultiSyncSigWordState n} {t : MultiSessionState n (Fin m) (MultiSyncSigWordState n)}
    (h : JucMultiIdealRel m n κ c mc C s t) (j : Fin m) :
    JucMultiIdealRel m n κ c mc C s
      { t with sessions := (Function.update t.sessions j
        (some ((t.sessions j).getD (MultiSyncSigWordState.init c mc C)))) } := by
  obtain ⟨tjc, tjmc, tjcor, tjgs⟩ := h.slot j
  refine ⟨h.capEq, h.msgCapEq, h.corEq, h.secEq, h.tCorEq, fun j' tj' hj' => ?_, fun j' k' => ?_⟩
  · by_cases he : j' = j
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hj'
      subst hj'
      exact ⟨tjc, tjmc, tjcor⟩
    · exact h.sessMeta j' tj' (by simpa only [Function.update_of_ne he] using hj')
  · by_cases he : j' = j
    · subst he
      simpa only [Function.update_self] using tjgs k'
    · simpa only [Function.update_of_ne he] using h.getEq j' k'

private theorem JucMultiIdealRel.upsert {m n κ c mc : ℕ} {C : Finset (Fin n)}
    {s : MultiSyncSigWordState n} {t : MultiSessionState n (Fin m) (MultiSyncSigWordState n)}
    (h : JucMultiIdealRel m n κ c mc C s t) (j : Fin m) (k : MultiBCSid n)
    (cur : SyncSigWordState n) :
    let tj := (t.sessions j).getD (MultiSyncSigWordState.init c mc C)
    JucMultiIdealRel m n κ c mc C
      { s with sessions := Cslib.ForMathlib.List.upsertAssoc (jucPackSid m j k) cur s.sessions }
      { t with sessions := (Function.update t.sessions j
        (some { tj with sessions := Cslib.ForMathlib.List.upsertAssoc k cur tj.sessions })) } := by
  obtain ⟨tjc, tjmc, tjcor, tjgs⟩ := h.slot j
  refine ⟨h.capEq, h.msgCapEq, h.corEq, h.secEq, h.tCorEq, fun j' tj' hj' => ?_, fun j' k' => ?_⟩
  · by_cases he : j' = j
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hj'
      subst hj'
      exact ⟨tjc, tjmc, tjcor⟩
    · exact h.sessMeta j' tj' (by simpa only [Function.update_of_ne he] using hj')
  · simp only [MultiSyncSigWordState.getSession, lookup_upsertAssoc]
    by_cases he : j' = j
    · subst he
      simp only [Function.update_self, lookup_upsertAssoc]
      by_cases hk : k' = k
      · subst hk
        simp
      · have hne : jucPackSid m j' k' ≠ jucPackSid m j' k := fun e => hk (jucPackSid_injective e).2
        simpa only [hne, hk, beq_iff_eq, ↓reduceIte, MultiSyncSigWordState.getSession] using tjgs k'
    · have hne : jucPackSid m j' k' ≠ jucPackSid m j k := fun e => he (jucPackSid_injective e).1
      simpa only [hne, beq_iff_eq, ↓reduceIte, Function.update_of_ne he,
        MultiSyncSigWordState.getSession] using h.getEq j' k'

private theorem jucMultiIdealRel_step_aux {m n κ c mc : ℕ} {C : Finset (Fin n)} {R : Type}
    {s : MultiSyncSigWordState n} {t : MultiSessionState n (Fin m) (MultiSyncSigWordState n)}
    (h : JucMultiIdealRel m n κ c mc C s t) (j : Fin m) (k : MultiBCSid n)
    (fits : ℕ → Bool) (step : SyncSigWordState n → R × SyncSigWordState n) (rej : R) :
    let tj := (t.sessions j).getD (MultiSyncSigWordState.init c mc C)
    let lhs := if (jucPackSid m j k).sid < s.cap ∧ fits s.msgCap = true then
      let res := step (s.getSession (jucPackSid m j k))
      (res.1, { s with sessions := (Cslib.ForMathlib.List.upsertAssoc (jucPackSid m j k) res.2
        s.sessions) })
    else (rej, s)
    let rhs := if k.sid < tj.cap ∧ fits tj.msgCap = true then
      let res := step (tj.getSession k)
      (res.1, { tj with sessions := Cslib.ForMathlib.List.upsertAssoc k res.2 tj.sessions })
    else (rej, tj)
    lhs.1 = rhs.1 ∧ JucMultiIdealRel m n κ c mc C lhs.2
      { t with sessions := Function.update t.sessions j (some rhs.2) } := by
  obtain ⟨tjc, tjmc, -, tjgs⟩ := h.slot j
  have hiff : ((jucPackSid m j k).sid < s.cap ∧ fits s.msgCap = true) ↔
      (k.sid < ((t.sessions j).getD (MultiSyncSigWordState.init c mc C)).cap ∧
        fits ((t.sessions j).getD (MultiSyncSigWordState.init c mc C)).msgCap = true) := by
    rw [h.capEq, h.msgCapEq, tjc, tjmc, jucPackSid_sid_lt_iff]
  dsimp only
  by_cases h₁ : (jucPackSid m j k).sid < s.cap ∧ fits s.msgCap = true
  · have h₂ := hiff.mp h₁
    rw [ite_eq_left h₁, ite_eq_left h₂]
    refine ⟨congrArg (fun u => (step u).1) (tjgs k), ?_⟩
    have hu := h.upsert j k
      (step (((t.sessions j).getD (MultiSyncSigWordState.init c mc C)).getSession k)).2
    have heq : (step (s.getSession (jucPackSid m j k))).2 =
        (step (((t.sessions j).getD (MultiSyncSigWordState.init c mc C)).getSession k)).2 :=
      congrArg (fun u => (step u).2) (tjgs k)
    exact heq.symm ▸ hu
  · have h₂ : ¬ (k.sid < ((t.sessions j).getD (MultiSyncSigWordState.init c mc C)).cap ∧
        fits ((t.sessions j).getD (MultiSyncSigWordState.init c mc C)).msgCap = true) :=
      hiff.not.mp h₁
    rw [ite_eq_right h₁, ite_eq_right h₂]
    exact ⟨rfl, h.touch j⟩

private theorem lazyStep_pure {m n κ : ℕ} {S R : Type} {C : Finset (Fin n)}
    (init : S) (step : S → R × S) (j : Fin m) (tsess : Fin m → Option S) :
    lazySessionStep (pure init) (fun st => pure (step st)) j tsess
      (fun u => (⟨κ, C, u⟩ : MultiSessionState n (Fin m) S)) =
      (pure ((step ((tsess j).getD init)).1,
        ⟨κ, C, Function.update tsess j (some (step ((tsess j).getD init)).2)⟩) :
        ProbComp (R × MultiSessionState n (Fin m) S)) := by
  dsimp only [lazySessionStep]
  cases tsess j <;> rfl

private theorem jucMultiIdealRel_bisim {m n rounds : ℕ} (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin n)) (κ : ℕ)
    (prog : ProbOracleComp (execSpec n (SubSessionInput (Fin m) (MultiSyncSigIn n))
      (SyncSigOut n (List Bool)) (JucMultiSyncSigIdealQ m n) (SyncSigIdealR n)) Bool) :
    let F₁ := reindexIdeal (jucPackMultiIn m) (jucPackMultiBackQ m)
      (fMultiSyncSigWord n rounds (fun k => m * cap k) msgCap)
    let F₂ := (fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)
    ((corruptRouter C (F₁.toProtocol κ C)).run prog =
        (corruptRouter C (F₂.toProtocol κ C)).run prog) ∧
      ∀ [NeZero m] [NeZero n] {b L : ℕ} {σ : Type}
        (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)) (sO : σ),
        RepliesFitOn (corruptRouter C (F₁.toProtocol κ C)) WordInterface.empty
          (WordInterface.exec (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigIdealNetPort m n))
          b L o prog (MultiSyncSigWordState.init (m * cap κ) (msgCap κ) C) sO →
        RepliesFitOn (corruptRouter C (F₂.toProtocol κ C)) WordInterface.empty
          (WordInterface.exec (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigIdealNetPort m n))
          b L o prog ⟨κ, C, fun _ => none⟩ sO := by
  intro F₁ F₂
  have hres := pure_ideal_bisim (F₁ := F₁) (F₂ := F₂)
    (JucMultiIdealRel m n κ (cap κ) (msgCap κ) C) C κ
    (MultiSyncSigWordState.init (m * cap κ) (msgCap κ) C) ⟨κ, C, fun _ => none⟩ rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, (fun _ _ h => by cases h),
      (fun _ _ => by simp [MultiSyncSigWordState.getSession, MultiSyncSigWordState.init])⟩
    (fun _ => True)
    (fun i ⟨j, (k, x)⟩ (s : MultiSyncSigWordState n)
        (t : MultiSessionState n (Fin m) (MultiSyncSigWordState n)) h _ => by
      obtain ⟨h1, h2⟩ := jucMultiIdealRel_step_aux h j k (fun mc => syncSigInFits mc x)
        (fun st => st.onInput k.sender rounds i x) none
      rcases t with ⟨tsec, tcor, tsess⟩
      obtain ⟨rfl, rfl⟩ := And.intro h.secEq h.tCorEq
      refine ⟨_, _, _, rfl, ?_, h2⟩
      exact (lazyStep_pure (MultiSyncSigWordState.init (cap tsec) (msgCap tsec) tcor)
        (MultiSyncSigWordState.onInput rounds i (k, x)) j tsess).trans
        (congrArg (pure (f := ProbComp)) (Prod.ext (by
          dsimp only [MultiSyncSigWordState.onInput, jucPackMultiIn] at h1 ⊢
          exact h1.symm) rfl)))
    (fun ⟨j, (k, bq)⟩ (s : MultiSyncSigWordState n)
        (t : MultiSessionState n (Fin m) (MultiSyncSigWordState n)) h _ => by
      obtain ⟨h1, h2⟩ := jucMultiIdealRel_step_aux h j k (fun mc => syncSigBackQFits mc bq)
        (fun st => st.onBackdoor k.sender rounds bq) (DolevStrong.syncSigBackReject bq)
      rcases t with ⟨tsec, tcor, tsess⟩
      obtain ⟨rfl, rfl⟩ := And.intro h.secEq h.tCorEq
      refine ⟨_, _, _, rfl, ?_, h2⟩
      exact (lazyStep_pure (MultiSyncSigWordState.init (cap tsec) (msgCap tsec) tcor)
        (MultiSyncSigWordState.onBackdoor rounds (k, bq)) j tsess).trans
        (congrArg (pure (f := ProbComp)) (Prod.ext (by
          dsimp only [MultiSyncSigWordState.onBackdoor, jucPackMultiBackQ] at h1 ⊢
          exact h1.symm) rfl)))
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) prog)
  exact ⟨hres.1, fun o sO hf =>
    hres.2 (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigBackPort m n) o sO hf⟩

/-- Exact real-world execution equality for `jucMultiSyncSigProtocol`. -/
theorem eval_exec_jucMultiSyncSigReal_eq {n : ℕ} {AdvQ AdvR : Type} (S : WordSignatureScheme)
    (m rounds : ℕ) (cap msgCap : ℕ → ℕ) (A : JucMultiSyncSigAdv m n AdvQ AdvR)
    (C : Finset (Fin n)) (Z : JucMultiSyncSigEnv m n AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z κ z).eval =
      (exec (multiSyncSigProtocol S n rounds (fun k => m * cap k) msgCap) (dummyAdversary n _ _) C
        (jucMultiSyncSigLiftEnv m (absorbAdversary C A Z)) κ z).eval :=
  eval_exec_reindexProto (jucPackMultiIn m) (jucPackMultiNetQ m) _ A C Z κ z

/-- Exact ideal-world execution equality relating `(fMultiSyncSigWord ...).multiSession (Fin m)`
paired with `compSim (jucMultiSyncSigSim ...) A` to `fMultiSyncSigWord ... (m * cap)`. -/
theorem eval_exec_jucMultiSyncSigIdeal_eq {n : ℕ} {AdvQ AdvR : Type} (S : WordSignatureScheme)
    (m rounds : ℕ) [NeZero m] (cap msgCap : ℕ → ℕ) (A : JucMultiSyncSigAdv m n AdvQ AdvR)
    (C : Finset (Fin n)) (Z : JucMultiSyncSigEnv m n AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z κ z).eval =
      (exec (fMultiSyncSigWord n rounds (fun k => m * cap k) msgCap).toProtocol
        (multiSyncSigSim S n rounds (fun k => m * cap k)) C
        (jucMultiSyncSigLiftEnv m (absorbAdversary C A Z)) κ z).eval := by
  rw [exec_compSim, exec_eq_exec_dummy, exec_dummyAdversary, exec_eq_exec_dummy,
    exec_dummyAdversary]
  refine congrArg ProbComp.eval ((jucMultiIdealRel_bisim cap msgCap C κ _).1.symm.trans ?_)
  rw [mapExec_run_ideal]
  exact congrArg (fun p => (corruptRouter C _).run p)
    (mapExec_absorb_reindexSim (jucPackMultiIn m) (jucPackMultiRealQ m)
      (jucUnpackMultiIdealQ m) (jucPackMultiIdealQ m)
      (multiSyncSigSim S n rounds (fun k => m * cap k)) C (absorbAdversary C A Z) κ z
      (ProbOracleComp.QueriesSatisfy.of_forall
        (fun | .inl _ => trivial | .inr q => jucPackMultiIdealQ_unpack q) _))

/-! ### 5. Strict-PPT certificates, request-cost bounds, and `ExecCap` -/

/-- Uniform strict-PPT certificate for `jucMultiSyncSigProtocol`. -/
theorem jucMultiSyncSigProtocol_isPPT (S : WordSignatureScheme) (m n rounds : ℕ)
    [NeZero m] [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    (jucMultiSyncSigProtocol S m n rounds cap msgCap).IsPPT
      (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigNetPort m n) :=
  reindexProto_isPPT (by rfl) (by rfl) (cpt_jucPackMultiParty m n)
    (cpt_jucPackMultiNetQ m n)
    (multiSyncSigProtocol_isPPT S n rounds (ComputableInPolyTime.binary_mul' (.const m) hcap)
      hmsgCap)

/-- Uniform strict-PPT certificate for `jucMultiSyncSigSim`. -/
theorem jucMultiSyncSigSim_isPPT (S : WordSignatureScheme) (m n rounds : ℕ)
    [NeZero m] [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (jucMultiSyncSigSim S m n rounds cap).IsPPT
      (jucMultiSyncSigIdealNetPort m n) (jucMultiSyncSigRealNetPort m n) :=
  reindexSim_isPPT (by rfl) (by rfl) (cpt_jucPackMultiRealQ m n)
    (cpt_jucUnpackMultiIdealQ m n)
    (multiSyncSigSim_isPPT S n rounds (ComputableInPolyTime.binary_mul' (.const m) hcap))

/-- `jucMultiSyncSigLiftEnv m` preserves `Environment.IsPPT`. -/
theorem isPPT_jucMultiSyncSigLiftEnv {m n : ℕ} [NeZero m] [NeZero n]
    {Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n)}
    (hZ : Z.IsPPT (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n)) :
    (jucMultiSyncSigLiftEnv m Z).IsPPT (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n) :=
  liftEnv_isPPT (by rfl) (by rfl) (cpt_jucPackMultiParty m n)
    (cpt_jucPackMultiRealQ m n) hZ

/-- `jucMultiSyncSigLiftEnv m` preserves `HasPolyRequestCost` (linear factor `8 * m + 5`). -/
theorem hasPolyRequestCost_jucMultiSyncSigLiftEnv {m n : ℕ} [NeZero m] [NeZero n]
    {Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n)}
    (hZ : HasPolyRequestCost (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n) Z) :
    HasPolyRequestCost (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)
      (jucMultiSyncSigLiftEnv m Z) :=
  liftEnv_hasPolyRequestCost (8 * m + 5)
    length_jucPackMultiIn_le length_jucPackMultiRealQ_le hZ

/-- Per-activation outgoing `WordInterface.requestCost` bound for `jucMultiSyncSigSim` in terms of
`MultiSyncSigSimState.injectedSize` (arbitrary `cap`, no `S.EUFCMA`). -/
theorem isCostBounded_jucMultiSyncSigSim {m n : ℕ} [NeZero m] [NeZero n] (S : WordSignatureScheme)
    (rounds : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (q : JucMultiSyncSigRealQ m n)
    (st : MultiSyncSigSimState S n κ) :
    OracleComp.IsCostBounded (WordInterface.net (jucMultiSyncSigIdealNetPort m n)).requestCost
      (((jucMultiSyncSigSim S m n rounds cap κ C).handle q).run st)
      ((n * (n + 4) + st.injectedSize * (st.injectedSize + 2 * n + 5) + 2) *
        ((((jucMultiSyncSigRealNetPort m n).query q).length + 1) * (8 * m + 5) + 1) *
        (2 * m + 3)) := by
  have hq := length_jucPackMultiRealQ_le q
  have hbase := (isCostBounded_multiSyncSigSim S rounds (fun k => m * cap k) κ C
    (jucPackMultiRealQ m q) st).mul_of_le
    (cost' := Sum.elim (fun _ => 0) fun iq =>
      ((jucMultiSyncSigIdealNetPort m n).query (jucUnpackMultiIdealQ m iq)).length + 1)
    (c := 2 * m + 3) fun op => by
      rcases op with _ | iq
      · exact Nat.zero_le _
      · have hl := length_jucUnpackMultiIdealQ_le (m := m) iq
        change ((jucMultiSyncSigIdealNetPort m n).query (jucUnpackMultiIdealQ m iq)).length + 1 ≤
          (((multiSyncSigIdealNetPort n).query iq).length + 1) * (2 * m + 3)
        nlinarith
  refine (ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
    (cost := fun iq => ((jucMultiSyncSigIdealNetPort m n).query (jucUnpackMultiIdealQ m iq)).length
      + 1) (fun _ => OracleComp.IsCostBounded.query _) hbase).mono ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- One activation of `jucMultiSyncSigSim` grows `MultiSyncSigSimState.injectedSize` by at most
`(|q| + 1) * (16 * m + 10)` (arbitrary `cap`, no `S.EUFCMA`). -/
theorem injectedSize_jucMultiSyncSigSim_step_le {m n : ℕ} [NeZero m] [NeZero n]
    (S : WordSignatureScheme) (rounds : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : JucMultiSyncSigRealQ m n) (st : MultiSyncSigSimState S n κ)
    (y : SyncSigRealR n × MultiSyncSigSimState S n κ)
    (hy : y ∈ OracleComp.support (((jucMultiSyncSigSim S m n rounds cap κ C).handle q).run st)) :
    y.2.injectedSize ≤
      st.injectedSize + (((jucMultiSyncSigRealNetPort m n).query q).length + 1) *
        (16 * m + 10) := by
  have hs := injectedSize_multiSyncSigSim_step_le S rounds (fun k => m * cap k) κ C
    (jucPackMultiRealQ m q) st y (ProbOracleComp.support_simulate_subset _ _ hy)
  have hq := length_jucPackMultiRealQ_le q
  nlinarith

/-- Cap-hypothesis-free real-side `Computational.ProtocolCap` for `jucMultiSyncSigProtocol`. -/
theorem protocolCap_jucMultiSyncSigProtocol_of_cost (S : WordSignatureScheme) (m n rounds : ℕ)
    [NeZero m] [NeZero n] (cap msgCap : ℕ → ℕ) {Q R : Type} (A : JucMultiSyncSigAdv m n Q R)
    (C : Finset (Fin n)) (Z : JucMultiSyncSigEnv m n Q R)
    (hZ : HasPolyRequestCost (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n)
      (absorbAdversary C A Z)) :
    Computational.ProtocolCap (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigNetPort m n)
      (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z :=
  protocolCap_reindexProto (by rfl) (by rfl) (jucPackMultiIn m) (jucPackMultiNetQ m) _
    A C Z (protocolCap_multiSyncSigProtocol_of_cost S n rounds (fun k => m * cap k) msgCap
      (dummyAdversary n _ _) C (jucMultiSyncSigLiftEnv m (absorbAdversary C A Z))
      (by simpa only [absorbAdversary_dummy] using hasPolyRequestCost_jucMultiSyncSigLiftEnv hZ))

/-- Cap-hypothesis-free real-side `Computational.ExecCap` for `jucMultiSyncSigProtocol`. -/
theorem execCap_jucMultiSyncSigProtocol_of_cost (S : WordSignatureScheme) (m n rounds : ℕ)
    [NeZero m] [NeZero n] (cap msgCap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : JucMultiSyncSigAdv m n Q R} (hA : A.IsPPT (jucMultiSyncSigRealNetPort m n) control)
    (hA_cost : AdversaryRequestCostBounded (jucMultiSyncSigRealNetPort m n) control A)
    (C : Finset (Fin n)) (Z : JucMultiSyncSigEnv m n Q R)
    (hZ : HasPolyRequestCost (jucMultiSyncSigPartyPort m n) control Z) :
    Computational.ExecCap (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigNetPort m n) control
      (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z :=
  ⟨(hA.liftAdversary (party := jucMultiSyncSigPartyPort m n)).replyCapOn_of_cost C Z hZ,
    protocolCap_jucMultiSyncSigProtocol_of_cost S m n rounds cap msgCap A C Z
      (hasPolyRequestCost_absorbAdversary (jucMultiSyncSigPartyPort m n)
        (jucMultiSyncSigRealNetPort m n) control hA_cost C Z hZ)⟩

/-- Cap-hypothesis-free ideal-side `Computational.ProtocolCap` for
`(fMultiSyncSigWord ...).multiSession (Fin m)` paired with `jucMultiSyncSigSim`. -/
theorem protocolCap_multiSession_fMultiSyncSigWord_jucSim_of_cost (S : WordSignatureScheme)
    (m n rounds : ℕ) [NeZero m] [NeZero n] (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n))
    (hZ : HasPolyRequestCost (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n) Z) :
    Computational.ProtocolCap (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigBackPort m n)
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
      (jucMultiSyncSigSim S m n rounds cap) C Z := by
  obtain ⟨L, hL, hfit⟩ := (execCap_fMultiSyncSigWord_multiSyncSigSim_of_cost S n rounds
    (fun k => m * cap k) msgCap C (jucMultiSyncSigLiftEnv m Z)
    (hasPolyRequestCost_jucMultiSyncSigLiftEnv hZ)).2
  refine ⟨L, hL, fun e σ o sO s₀ hs₀ => ?_⟩
  obtain rfl : s₀ = ⟨e.secParam, C, fun _ => none⟩ := (PMF.mem_support_pure_iff _ _).mp hs₀
  refine (jucMultiIdealRel_bisim cap msgCap C e.secParam _).2 o sO
    (mapExec_repliesFitOn_ideal (p₁ := jucMultiSyncSigPartyPort m n)
      (p₂ := multiSyncSigPartyPort n) (b₁ := jucMultiSyncSigBackPort m n)
      (b₂ := multiSyncSigBackPort n) rfl rfl (jucPackMultiIn m) (jucPackMultiBackQ m) _ C
      e.secParam o _ _ sO (Eq.mpr (congrArg (fun p => RepliesFitOn
        (corruptRouter C ((fMultiSyncSigWord n rounds (fun k => m * cap k) msgCap).toProtocol
          e.secParam C)) WordInterface.empty
        (WordInterface.exec (multiSyncSigPartyPort n) (multiSyncSigIdealNetPort n))
        e.replyBound (L e) o p
        (MultiSyncSigWordState.init (m * cap e.secParam) (msgCap e.secParam) C) sO)
        (mapExec_absorb_reindexSim (jucPackMultiIn m) (jucPackMultiRealQ m)
          (jucUnpackMultiIdealQ m) (jucPackMultiIdealQ m)
          (multiSyncSigSim S n rounds (fun k => m * cap k)) C Z e.secParam e.aux
          (ProbOracleComp.QueriesSatisfy.of_forall
            (fun | .inl _ => trivial | .inr q => jucPackMultiIdealQ_unpack q) _)))
        (hfit e σ o sO _ ((PMF.mem_support_pure_iff _ _).mpr rfl))))

/-- Ideal-side `Computational.ExecCap` paired with `jucMultiSyncSigSim` (no `S.EUFCMA`). -/
theorem execCap_multiSession_fMultiSyncSigWord_jucSim_of_cost (S : WordSignatureScheme)
    (m n rounds : ℕ) [NeZero m] [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n))
    (hZ : HasPolyRequestCost (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n) Z) :
    Computational.ExecCap (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigBackPort m n)
      (jucMultiSyncSigRealNetPort m n)
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
      (jucMultiSyncSigSim S m n rounds cap) C Z :=
  ⟨((jucMultiSyncSigSim_isPPT S m n rounds hcap).liftAdversary
      (party := jucMultiSyncSigPartyPort m n)).replyCapOn_of_cost C Z hZ,
    protocolCap_multiSession_fMultiSyncSigWord_jucSim_of_cost S m n rounds cap msgCap C Z hZ⟩

/-- Ideal-side `Computational.ExecCap` paired with `compSim (jucMultiSyncSigSim ...) A`. -/
theorem execCap_multiSession_fMultiSyncSigWord_compSim_of_cost (S : WordSignatureScheme)
    (m n rounds : ℕ) [NeZero m] [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (msgCap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) {A : JucMultiSyncSigAdv m n Q R}
    (hA : A.IsPPT (jucMultiSyncSigRealNetPort m n) control)
    (hA_cost : AdversaryRequestCostBounded (jucMultiSyncSigRealNetPort m n) control A)
    (C : Finset (Fin n)) (Z : JucMultiSyncSigEnv m n Q R)
    (hZ : HasPolyRequestCost (jucMultiSyncSigPartyPort m n) control Z) :
    Computational.ExecCap (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigBackPort m n) control
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
      (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z := by
  refine ⟨Computational.adversaryCap_compSim_of_cost (jucMultiSyncSigPartyPort m n)
      (jucMultiSyncSigRealNetPort m n) (jucMultiSyncSigIdealNetPort m n) control
      (jucMultiSyncSigSim_isPPT S m n rounds hcap) hA hA_cost C Z hZ, ?_⟩
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (compSim (jucMultiSyncSigSim S m n rounds cap) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_multiSession_fMultiSyncSigWord_jucSim_of_cost S m n rounds cap msgCap C _
    (hasPolyRequestCost_absorbAdversary (jucMultiSyncSigPartyPort m n)
      (jucMultiSyncSigRealNetPort m n) control hA_cost C Z hZ)

/-! ### 6. Exact `0`-error endpoints, concrete EUF-CMA bound, and `Profile.execCut` witnesses -/

/-- Exact `0`-error endpoint at `C = ∅` for `jucMultiSyncSigProtocol` (arbitrary `cap, msgCap`). -/
theorem eval_exec_jucMultiSyncSig_of_empty {n : ℕ} {AdvQ AdvR : Type} (S : WordSignatureScheme)
    (m rounds : ℕ) [NeZero m] (cap msgCap : ℕ → ℕ) (A : JucMultiSyncSigAdv m n AdvQ AdvR)
    (Z : JucMultiSyncSigEnv m n AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (jucMultiSyncSigProtocol S m n rounds cap msgCap) A ∅ Z κ z).eval =
      (exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) ∅ Z κ z).eval := by
  rw [eval_exec_jucMultiSyncSigReal_eq, eval_exec_jucMultiSyncSigIdeal_eq]
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_multiSyncSigProtocol_of_empty S rounds (fun k => m * cap k) msgCap
      (dummyAdversary n _ _) (jucMultiSyncSigLiftEnv m (absorbAdversary ∅ A Z)) κ z

/-- Exact `0`-error endpoint at `C = Finset.univ` for `jucMultiSyncSigProtocol`. -/
theorem eval_exec_jucMultiSyncSig_of_univ {n : ℕ} {AdvQ AdvR : Type} (S : WordSignatureScheme)
    (m rounds : ℕ) [NeZero m] (cap msgCap : ℕ → ℕ) (A : JucMultiSyncSigAdv m n AdvQ AdvR)
    (Z : JucMultiSyncSigEnv m n AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (jucMultiSyncSigProtocol S m n rounds cap msgCap) A Finset.univ Z κ z).eval =
      (exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) Finset.univ Z κ z).eval := by
  rw [eval_exec_jucMultiSyncSigReal_eq, eval_exec_jucMultiSyncSigIdeal_eq]
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_multiSyncSigProtocol_of_univ S rounds (fun k => m * cap k) msgCap
      (dummyAdversary n _ _) (jucMultiSyncSigLiftEnv m (absorbAdversary Finset.univ A Z)) κ z

/-- Concrete `(n - C.card)`-loss EUF-CMA advantage bound for `jucMultiSyncSigProtocol` (no `m` or
`cap` loss factor, arbitrary `cap, msgCap`, no `S.EUFCMA` or `IsPPT`). -/
theorem advantage_jucMultiSyncSig_le_eufCma {n : ℕ} {AdvQ AdvR : Type} (S : WordSignatureScheme)
    (m rounds : ℕ) [NeZero m] (cap msgCap : ℕ → ℕ) (A : JucMultiSyncSigAdv m n AdvQ AdvR)
    (C : Finset (Fin n)) (Z : JucMultiSyncSigEnv m n AdvQ AdvR) (draw : Computational.Sampler)
    (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z)
          draw κ)
        (Computational.sampled
          (exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
            (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n rounds (fun k => m * cap k)
          msgCap C (jucMultiSyncSigLiftEnv m (absorbAdversary C A Z)) draw) κ).eval := by
  refine (congrArg₂ Game.advantage
    (congrArg (PMF.bind _) (funext
      (eval_exec_jucMultiSyncSigReal_eq S m rounds cap msgCap A C Z κ)))
    (congrArg (PMF.bind _) (funext
      (eval_exec_jucMultiSyncSigIdeal_eq S m rounds cap msgCap A C Z κ)))).trans_le ?_
  simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using
    advantage_multiSyncSigProtocol_le_eufCma S rounds (fun k => m * cap k) msgCap
      (dummyAdversary n _ _) C (jucMultiSyncSigLiftEnv m (absorbAdversary C A Z)) draw κ

/-- Strict oracle-PPT certificate for the cut EUF-CMA forger `multiSyncSigCutForger` driven by
`jucMultiSyncSigLiftEnv m Z`. -/
theorem isOraclePPT_jucMultiSyncSigCutForger (S : WordSignatureScheme) (m n rounds : ℕ)
    [NeZero m] [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) (C : Finset (Fin n))
    {Z : JucMultiSyncSigEnv m n (JucMultiSyncSigRealQ m n) (SyncSigRealR n)}
    (hZ : Z.IsPPT (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {sigBound : ℕ → ℕ → ℕ}
    (hsig : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {replyCap : EnvParam → ℕ} (hrc : ComputableInPolyTime replyCap encEnvParam encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (multiSyncSigCutForger S n rounds (fun k => m * cap k) msgCap C
        (jucMultiSyncSigLiftEnv m Z) draw sigBound replyCap) :=
  isOraclePPT_multiSyncSigCutForger S n rounds (ComputableInPolyTime.binary_mul' (.const m) hcap)
    hmsgCap C (isPPT_jucMultiSyncSigLiftEnv hZ) hdraw hsig hrc

/-- Computational closeness of `jucMultiSyncSigProtocol` and
`(fMultiSyncSigWord ...).multiSession (Fin m)` under `S.EUFCMA`. -/
theorem jucMultiSyncSig_close (S : WordSignatureScheme) (hS : S.EUFCMA) (m n rounds : ℕ)
    [NeZero m] [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) {Q R : Type}
    (A : JucMultiSyncSigAdv m n Q R) (C : Finset (Fin n)) (Z : JucMultiSyncSigEnv m n Q R)
    (hZ : (absorbAdversary C A Z).IsPPT (jucMultiSyncSigPartyPort m n)
      (jucMultiSyncSigRealNetPort m n))
    (hcost : HasPolyRequestCost (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n)
      (absorbAdversary C A Z)) :
    Computational.Close (exec (jucMultiSyncSigProtocol S m n rounds cap msgCap) A C Z)
      (exec ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
        (compSim (jucMultiSyncSigSim S m n rounds cap) A) C Z) := by
  have hcl := multiSyncSig_close S hS n rounds (ComputableInPolyTime.binary_mul' (.const m) hcap)
    hmsgCap (dummyAdversary n _ _) C (jucMultiSyncSigLiftEnv m (absorbAdversary C A Z))
    (by simpa only [absorbAdversary_dummy] using isPPT_jucMultiSyncSigLiftEnv hZ)
    (protocolCap_multiSyncSigProtocol_of_cost S n rounds (fun k => m * cap k) msgCap _ C _
      (by simpa only [absorbAdversary_dummy] using hasPolyRequestCost_jucMultiSyncSigLiftEnv hcost))
  refine (Computational.Close.of_eval_eq (eval_exec_jucMultiSyncSigReal_eq S m rounds cap msgCap
    A C Z)).trans (hcl.trans (Computational.Close.of_eval_eq fun κ z => ?_))
  rw [eval_exec_jucMultiSyncSigIdeal_eq, exec_compSim, absorbAdversary_dummy]

/-- `Profile.execCut`-hardened dummy-adversary witness under `S.EUFCMA` (fixed `m, n ≥ 1`,
`rounds`, static corruption, pull-only word-port UC over `fMultiSyncNet`; not ITM UC
[CanettiRabin2003] or `Computational.Realizes`). -/
theorem jucMultiSyncSig_execCut_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (m n rounds : ℕ) [NeZero m] [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (jucMultiSyncSigPartyPort m n) (jucMultiSyncSigRealNetPort m n)
      (jucMultiSyncSigSubSource m n (jucMultiSyncSigRealNetPort m n))
      (jucMultiSyncSigSubTarget m n rounds cap msgCap (jucMultiSyncSigRealNetPort m n))
      (jucMultiSyncSigProtocol S m n rounds cap msgCap)
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
      (dummyAdversary n _ _) (jucMultiSyncSigSim S m n rounds cap) where
  eligible := ⟨jucMultiSyncSigSim_isPPT S m n rounds hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_multiSession_fMultiSyncSigWord_jucSim_of_cost S m n rounds hcap
    msgCap C Z hZ.2⟩
  close C Z hZ := by
    refine (jucMultiSyncSig_close S hS m n rounds hcap hmsgCap (dummyAdversary n _ _) C Z
      (by simpa only [absorbAdversary_dummy] using hZ.1)
      (by
        have hZc : HasPolyRequestCost (jucMultiSyncSigPartyPort m n)
            (jucMultiSyncSigRealNetPort m n) Z := hZ.2
        rwa [absorbAdversary_dummy])).trans
      (Computational.Close.of_eval_eq fun κ z => ?_)
    rw [exec_compSim, absorbAdversary_dummy]

/-- `Profile.execCut`-hardened witness pairing any eligible adversary `A` with
`compSim (jucMultiSyncSigSim ...) A` under `S.EUFCMA`. -/
theorem jucMultiSyncSig_execCut_admissible_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (m n rounds : ℕ) [NeZero m] [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : JucMultiSyncSigAdv m n Q R}
    (hA : (jucMultiSyncSigSubSource m n control).Eligible control A) :
    Computational.Witness (jucMultiSyncSigPartyPort m n) control
      (jucMultiSyncSigSubSource m n control)
      (jucMultiSyncSigSubTarget m n rounds cap msgCap control)
      (jucMultiSyncSigProtocol S m n rounds cap msgCap)
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol
      A (compSim (jucMultiSyncSigSim S m n rounds cap) A) :=
  { eligible := ⟨hA.2.isPPT_compSim (jucMultiSyncSigSim_isPPT S m n rounds hcap), trivial⟩
    carry := fun C Z hZ => ⟨hZ.1, execCap_multiSession_fMultiSyncSigWord_compSim_of_cost S m n
      rounds hcap msgCap control hA.1 hA.2.requestCostBounded C Z hZ.2⟩
    close := fun C Z hZ => jucMultiSyncSig_close S hS m n rounds hcap hmsgCap A C Z
      (hZ.1.absorbAdversary_of_reachable hA.1 C
        ((hA.1.liftAdversary (party := jucMultiSyncSigPartyPort m n)).replyCapOn_of_cost C Z hZ.2))
      (hasPolyRequestCost_absorbAdversary (jucMultiSyncSigPartyPort m n)
        (jucMultiSyncSigRealNetPort m n) control hA.2.requestCostBounded C Z hZ.2) }

/-- `Profile.execCut`-hardened `Computational.EmulatesOn` of
`(fMultiSyncSigWord ...).multiSession (Fin m)` by `jucMultiSyncSigProtocol` under `S.EUFCMA`
(fixed `m, n ≥ 1`, `rounds`, static corruption, `SteadyAdversaryAdmissible` adversaries,
`HasPolyRequestCost` environments; not ITM UC [CanettiRabin2003] or `Computational.Realizes`). -/
theorem jucMultiSyncSig_emulatesOn_execCut_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (m n rounds : ℕ) [NeZero m] [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucMultiSyncSigPartyPort m n) control
      (jucMultiSyncSigSubSource m n control)
      (jucMultiSyncSigSubTarget m n rounds cap msgCap control)
      (jucMultiSyncSigProtocol S m n rounds cap msgCap)
      ((fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m)).toProtocol :=
  fun _ hA => ⟨_, jucMultiSyncSig_execCut_admissible_witness S hS m n rounds hcap hmsgCap
    control hA⟩

end Cslib.Crypto.Protocols.UC
end
