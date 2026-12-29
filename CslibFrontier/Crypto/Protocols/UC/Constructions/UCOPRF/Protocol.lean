/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Hashed-DH (`2HashDH`) UC OPRF: Protocol and Local Random Oracle

This module defines the two-party Hashed-DH (`2HashDH` / `OPRF1`) oblivious pseudorandom function
protocol `oprfReal` over a `DecodablePrimeOrderGroupFamily` `F` in the local
$\mathcal{F}_{\mathrm{ro}}$-hybrid model (`Cslib.Crypto.Protocols.UC.fro`), together with
honest-run correctness of `oprfHybridHandle` under `C = ∅`, word-level blinding/unblinding
cancellation, and constant-polynomial call-budget certificates.

The protocol evaluates $F'_k(x) = H_2(x, H_1(d, x)^k)$ (additively `H₂(x, k • H₁(d, x))`, following
the `2HashDH` construction of [JareckiKiayiasKrawczyk2014], locator not verified, and
[BonehShoup2023], Section 11.6.3, equation (11.21) and Protocol `OPRF1`, pp. 454–455) over sampled
group parameters `d ← gen κ`.

```text
┌────────────────────────────────────────────────────────────────────────────┐
│  Protocol oprfReal = oprfHybrid^oprfRO  (Server P₀, Client P₁; group F)    │
├────────────────────────────────────────────────────────────────────────────┤
│  Init(κ, C):   d ← gen κ; k ← (ZMod (F.order d))ˣ                          │
│  RO oprfRO:    H₁(d', x) ← (ZMod (F.order d'))ˣ • g_{d'}  (always ≠ 0)     │
│                H₂(x, u)  ← {0, ..., 2^(outBits κ) - 1}                     │
│                                                                            │
│  Client P₁ (eval x)           Network (OPRFNetQ)         Server P₀ (allow) │
│    h ← H₁(d, x)                                            allowed += 1    │
│    r ← (ZMod q)ˣ                                                           │
│    a := r • h   ──readBlinded──▶  a  ──deliverToServer──▶  if k%q≠0 ∧      │
│                                                             used<allowed ∧ │
│                                                             authOk ∧       │
│                                                             isElem(d,a) ∧  │
│                                                             a ≠ 0:         │
│                                                            b := k • a      │
│    if authOk    ◀──deliverToClient── b ◀──readResponse───  used += 1       │
│     ∧ isElem(d,b) ∧ b ≠ 0:                                                 │
│      u := r⁻¹ • b             (C = ∅: authOk enforces recorded wire msgs)  │
│      ready := H₂(x, u)        Server direct (serverEval x):                │
│    (poll ──▶ ready)             if k%q≠0 then H₂(x, k • H₁(d, x))          │
└────────────────────────────────────────────────────────────────────────────┘
```

## Model-specific mechanics (pull vs. textbook push)

* **Pull-only wire buffers and ticket timing:** Because
  `CslibFrontier/Crypto/Protocols/UC/Execution.lean` is pull-driven, the honest client's blinded
  message waits in `clientPending` until read by `readBlinded` and delivered by `deliverToServer`,
  and the honest server's response waits in `serverResp` until read by `readResponse` and delivered
  by `deliverToClient`. Server `0` pre-authorizes evaluations via `allow`; `oprfHybrid` consumes a
  ticket (`used := used + 1`) at `deliverToServer`, whereas `foprf` consumes a ticket at `deliver`
  (or corrupted-client `eval`).
* **Authenticated single-slot wire delivery and group validation:** Under `C = ∅`,
  `deliverToServer` accepts only the honest client's recorded `blindedMsg` (while
  `serverResp.isNone`), and `deliverToClient` accepts only the honest server's recorded
  `serverResp`, modeling an authenticated point-to-point channel. When a peer is corrupted
  (`1 ∈ C` or `0 ∈ C`), the adversary may deliver arbitrary valid non-identity group words
  (`F.isElem (d, ·) = true` and `· != F.encode d 0`); both `deliverToServer` and `deliverToClient`
  check `F.isElem (d, ·)` and `· != F.encode d 0` before applying `F.smul` or `unblindWord`
  (matching the server-side group-membership check of [BonehShoup2023], Section 11.6.3,
  Remark 11.3, p. 456).
* **Non-identity wire validation and nonzero server key:** Both `allowDeliverToServer` and
  `allowDeliverToClient` reject the group identity `F.encode desc 0`, preventing a corrupted peer
  from collapsing the unblinded element or server response to `0`. `oprfHybrid.init` draws the
  server key `k` uniformly from `(ZMod (F.order d))ˣ` (never `0`), and `oprfHybridHandle` fails
  closed on `serverEval` and `deliverToServer` if `s.key % F.order s.desc = 0`. Similarly,
  `oprfROSample` draws `H₁(d, x)` from `(ZMod (F.order d))ˣ • g`, so `H₁` never outputs `0`.

## Scope

This module defines `oprfRO`, `oprfHybrid`, and `oprfReal`, proves honest-run correctness of
`oprfHybridHandle` under `C = ∅` (`oprfHonestRun_eval`, `oprfHonestRun_eq_serverEval`), and
certifies constant-polynomial call budgets (`oprfRO_polyBounded`, `oprfHybrid_polyBounded`,
`oprfReal_polyBounded`).

Exact black-box execution equality whenever the server is corrupted (`0 ∈ C`) in the typed pull
and programmable-RO model is proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/RealUnified.lean`
(`eval_exec_oprf_of_serverCorrupt`, covering both `C = {0}` and `C = {0, 1}`), along
with the universal until-bad advantage bound `advantage_oprf_le_bad`, using the candidate simulator
in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Sim.lean` (`oprfSim`,
`oprfSim_polyBounded`) and the function-table presentation in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Model.lean`. The remaining honest-server
Gap-CDH / one-more gap Diffie–Hellman reductions (`C = ∅`, `C = {1}`) and strict machine
polynomial-time execution remain tracked in `#8377`
(https://github.com/cslib-community/cslib-frontier/issues/8377#issuecomment-7379845332), `#5293`,
and `#6043`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.UnitScalar`, `Cslib.Crypto.Protocols.UC.OPRF.blindWord`,
  `Cslib.Crypto.Protocols.UC.OPRF.unblindWord`: word-level blinding and unblinding operations used
  by `oprfHybridHandle`.
* `Cslib.Crypto.Protocols.UC.OPRF.OPRFROQuery`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFROValue`,
  `Cslib.Crypto.Protocols.UC.OPRF.sampleUnitElem`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfROSample`, `Cslib.Crypto.Protocols.UC.OPRF.oprfRO`: local
  random oracle for `H₁` and `H₂`.
* `Cslib.Crypto.Protocols.UC.OPRF.ClientSession`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFNetQ`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFNetR`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFProtoState`,
  `Cslib.Crypto.Protocols.UC.OPRF.allowDeliverToServer`,
  `Cslib.Crypto.Protocols.UC.OPRF.allowDeliverToClient`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHybridHandle`, `Cslib.Crypto.Protocols.UC.OPRF.oprfHybrid`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfReal`: `fro`-hybrid and composed real protocols (with handler
  helpers `callRO`, `extractGroupElem`, `extractDigest`).
* `Cslib.Crypto.Protocols.UC.OPRF.fixedOPRFRO`, `Cslib.Crypto.Protocols.UC.OPRF.oprfHonestRun`:
  deterministic-oracle answerer and full honest-run sequence of `oprfHybridHandle`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.oprfHonestRun_eval`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHonestRun_eq_serverEval`: honest-run correctness of
  `oprfHybridHandle` under `C = ∅` and exact agreement with `serverEval`.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfRO_polyBounded`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfReal_polyBounded`: constant-polynomial call budgets.

The algebraic cancellation and round-trip lemmas (`unblindWord_smul_blindWord`, `isElem_blindWord`,
`isElem_unblindWord`, `blindWord_unblindWord`, `unblindWord_blindWord`, `unblindWord_unblindWord`)
support `oprfHonestRun_eval` and downstream UC proofs.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified): `2HashDH`
  OPRF protocol.
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu, *Highly-Efficient and Composable Password-Protected
  Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)*][JareckiKiayiasKrawczykXu2016]
  (locator not verified): ticketed UC OPRF framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3, equation (11.21), Protocol `OPRF1`, and Remark 11.3, pp. 454–456.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Polynomial
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Group-word blinding helpers -/

/-- Non-dependent pair storing a unit scalar `r : (ZMod q)ˣ` and its inverse `r⁻¹` in `ℕ`. -/
structure UnitScalar : Type where
  /-- Canonical representative of `r`. -/
  fwd : ℕ
  /-- Canonical representative of `r⁻¹`. -/
  inv : ℕ
  deriving DecidableEq, Repr

/-- Convert `r : (ZMod q)ˣ` into its `UnitScalar` pair. -/
@[expose] def UnitScalar.ofUnit {q : ℕ} (r : (ZMod q)ˣ) : UnitScalar :=
  { fwd := r.val.val, inv := (r⁻¹ : (ZMod q)ˣ).val.val }

/-- Blind an encoded group element `h` by `sc : UnitScalar` (`F.smul (d, sc.fwd, h)`). -/
@[expose] def blindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) (h : List Bool) : List Bool :=
  F.smul (d, sc.fwd, h)

/-- Unblind an encoded group element `b` by `sc : UnitScalar` (`F.smul (d, sc.inv, b)`). -/
@[expose] def unblindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) (b : List Bool) : List Bool :=
  F.smul (d, sc.inv, b)

/-- `blindWord` with `UnitScalar.ofUnit r` multiplies an encoded group element by `r`. -/
@[simp] theorem blindWord_ofUnit_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) (h : F.Carrier d) :
    blindWord F d (UnitScalar.ofUnit r) (F.encode d h) = F.encode d (r • h) := by
  dsimp only [blindWord, UnitScalar.ofUnit]
  rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def]

/-- `unblindWord` with `UnitScalar.ofUnit r` multiplies an encoded group element by `r⁻¹`. -/
@[simp] theorem unblindWord_ofUnit_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) (b : F.Carrier d) :
    unblindWord F d (UnitScalar.ofUnit r) (F.encode d b) = F.encode d (r⁻¹ • b) := by
  dsimp only [unblindWord, UnitScalar.ofUnit]
  rw [F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def]

/-- Word-level cancellation of `OPRF1`: unblinding `k • (r • h)` recovers `k • h`. -/
theorem unblindWord_smul_blindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ℕ) (r : (ZMod (F.order d))ˣ) (h : F.Carrier d) :
    unblindWord F d (UnitScalar.ofUnit r)
        (F.smul (d, k, blindWord F d (UnitScalar.ofUnit r) (F.encode d h))) =
      F.smul (d, k, F.encode d h) := by
  rw [blindWord_ofUnit_encode, F.smul_encode, unblindWord_ofUnit_encode, F.smul_encode,
    Units.smul_def r h, smul_comm (k : ZMod (F.order d)) (r : ZMod (F.order d)) h,
    ← Units.smul_def r ((k : ZMod (F.order d)) • h), inv_smul_smul]

/-- Blinding a valid encoded group element by any `UnitScalar` produces a valid encoded group
element. -/
theorem isElem_blindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) {w : List Bool} (hw : F.isElem (d, w) = true) :
    F.isElem (d, blindWord F d sc w) = true := by
  obtain ⟨x, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hw
  dsimp only [blindWord]
  rw [F.smul_encode, F.isElem_encode]

/-- Unblinding a valid encoded group element by any `UnitScalar` produces a valid encoded group
element. -/
theorem isElem_unblindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) {b : List Bool} (hb : F.isElem (d, b) = true) :
    F.isElem (d, unblindWord F d sc b) = true := by
  obtain ⟨x, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hb
  dsimp only [unblindWord]
  rw [F.smul_encode, F.isElem_encode]

/-- Blinding after unblinding by the same unit `r` recovers any valid encoded group element. -/
theorem blindWord_unblindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) {u : List Bool} (hu : F.isElem (d, u) = true) :
    blindWord F d (.ofUnit r) (unblindWord F d (.ofUnit r) u) = u := by
  obtain ⟨x, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hu
  rw [unblindWord_ofUnit_encode, blindWord_ofUnit_encode, smul_inv_smul]

/-- Unblinding after blinding by the same unit `r` recovers any valid encoded group element. -/
theorem unblindWord_blindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) {w : List Bool} (hw : F.isElem (d, w) = true) :
    unblindWord F d (.ofUnit r) (blindWord F d (.ofUnit r) w) = w := by
  obtain ⟨x, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hw
  rw [blindWord_ofUnit_encode, unblindWord_ofUnit_encode, inv_smul_smul]

/-- Unblinding by a product unit `r * t` factors as unblinding by `r` then by `t`. -/
theorem unblindWord_unblindWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r t : (ZMod (F.order d))ˣ) {b : List Bool} (hb : F.isElem (d, b) = true) :
    unblindWord F d (.ofUnit (r * t)) b =
      unblindWord F d (.ofUnit t) (unblindWord F d (.ofUnit r) b) := by
  obtain ⟨x, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hb
  rw [unblindWord_ofUnit_encode, unblindWord_ofUnit_encode, unblindWord_ofUnit_encode,
    mul_inv_rev, mul_smul]

/-! ### Local random oracle `oprfRO` -/

/-- Domain-separated queries to `oprfRO`: `H₁` (`hashGroup`) and `H₂` (`hashOut`). -/
inductive OPRFROQuery (F : DecodablePrimeOrderGroupFamily) : Type
  /-- Hash `input` to `u • g` for uniform `u : (ZMod (F.order desc))ˣ` (always nonzero). -/
  | hashGroup (desc : F.Desc) (input : List Bool)
  /-- Hash `(input, elem)` to a uniform `outBits κ`-bit digest. -/
  | hashOut (input : List Bool) (elem : List Bool)

/-- Replies of `oprfRO`. -/
inductive OPRFROValue : Type
  /-- Encoded nonzero element of `F.Carrier d` returned by `H₁`. -/
  | groupElem (word : List Bool)
  /-- `outBits κ`-bit digest returned by `H₂`. -/
  | digest (val : ℕ)
  deriving DecidableEq, Repr

instance (F : DecodablePrimeOrderGroupFamily) : BEq (OPRFROQuery F) where
  beq
    | .hashGroup d₁ x₁, .hashGroup d₂ x₂ => F.encDesc d₁ == F.encDesc d₂ && x₁ == x₂
    | .hashOut x₁ w₁, .hashOut x₂ w₂ => x₁ == x₂ && w₁ == w₂
    | _, _ => false

instance (F : DecodablePrimeOrderGroupFamily) : LawfulBEq (OPRFROQuery F) where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true at h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rw [F.encDesc.injective h.1, h.2]
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · change (_ == _ && _ == _) = true at h
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rw [h.1, h.2]
  rfl {a} := by
    cases a
    · change (F.encDesc _ == F.encDesc _ && _ == _) = true; simp
    · change (_ == _ && _ == _) = true; simp

/-- Sample a uniform unit scalar `u : (ZMod (F.order d))ˣ` together with its encoded group
element `F.encode d (u • F.generator d)` (nonzero since `F.generator d` has prime order). -/
@[expose] noncomputable def sampleUnitElem (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    ProbComp ((ZMod (F.order d))ˣ × List Bool) := do
  let u ← ProbComp.uniform (ZMod (F.order d))ˣ
  return (u, F.encode d (u • F.generator d))

/-- `sampleUnitElem F d` makes one private sample call. -/
theorem sampleUnitElem_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    (sampleUnitElem F d).IsQueryBounded 1 :=
  (ProbComp.isQueryBounded_uniform (ZMod (F.order d))ˣ).bind_pure

/-- Fresh-answer sampler for `oprfRO`. -/
@[expose] noncomputable def oprfROSample (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) : OPRFROQuery F → ProbComp OPRFROValue
  | .hashGroup d _ => do
    let (_, w) ← sampleUnitElem F d
    return .groupElem w
  | .hashOut _ _ => do
    let y ← dyadicSample outBits κ
    return .digest y

/-- Local random oracle $\mathcal{F}_{\mathrm{ro}}$ instantiating `UC.fro 2`. -/
noncomputable abbrev oprfRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 (OPRFROQuery F) OPRFROValue (OPRFROQuery F) OPRFROValue :=
  fro 2 (oprfROSample F outBits)

/-- `oprfRO F outBits` has polynomial call budget `1`. -/
theorem oprfRO_polyBounded (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) :
    (oprfRO F outBits).toProtocol.PolyBounded 1 := by
  have hb : ∀ κ q, (oprfROSample F outBits κ q).IsQueryBounded 1 := by
    intro κ q; cases q with
    | hashGroup d _ => exact (sampleUnitElem_isQueryBounded F d).bind_pure
    | hashOut _ _ => exact (dyadicSample_isQueryBounded outBits κ).bind_pure
  simpa only [Polynomial.C_1] using fro_polyBounded 2 hb

/-- Extract the encoded group word from an `oprfRO` reply to `hashGroup`. -/
@[expose] def extractGroupElem : Option OPRFROValue → List Bool
  | some (.groupElem w) => w
  | _ => []

/-- Extract the digest from an `oprfRO` reply to `hashOut`. -/
@[expose] def extractDigest : Option OPRFROValue → ℕ
  | some (.digest y) => y
  | _ => 0

/-! ### Hashed-DH OPRF hybrid and composed real protocols -/

/-- Active honest-client session stored in `OPRFProtoState`. -/
structure ClientSession : Type where
  /-- Client input `x`. -/
  input : List Bool
  /-- Blinding unit and its inverse. -/
  blind : UnitScalar
  /-- Blinding message `a = r • H₁(d, x)` exposed on the network. -/
  blindedMsg : List Bool
  deriving DecidableEq, Repr

/-- Own network queries of `oprfHybrid`. -/
inductive OPRFNetQ : Type
  /-- Read the sampled group description `d`. -/
  | readParams
  /-- Read the honest client's pending blinded element `a`. -/
  | readBlinded
  /-- Deliver a blinded element `a` to honest server `0`. -/
  | deliverToServer (a : List Bool)
  /-- Read the honest server's outgoing response `b`. -/
  | readResponse
  /-- Deliver a server response `b` to honest client `1`. -/
  | deliverToClient (b : List Bool)
  deriving DecidableEq, Repr

/-- Own network replies of `oprfHybrid`. -/
inductive OPRFNetR (Desc : Type) : Type
  /-- Public group description `d`. -/
  | params (d : Desc)
  /-- Optional wire message. -/
  | msg (w : Option (List Bool))
  /-- Delivery acknowledgment. -/
  | ack
  deriving DecidableEq, Repr

/-- Full network queries of `oprfReal`. -/
abbrev OPRFRealNetQ (F : DecodablePrimeOrderGroupFamily) : Type :=
  OPRFNetQ ⊕ RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F)

/-- Full network replies of `oprfReal`. -/
abbrev OPRFRealNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  OPRFNetR F.Desc ⊕ RoutedNetR OPRFROValue OPRFROValue

/-- Local state of `oprfHybrid F gen`. -/
structure OPRFProtoState (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Public group description sampled at initialization. -/
  desc : F.Desc
  /-- Server `0`'s nonzero secret key exponent in `{1, ..., F.order desc - 1}`. -/
  key : ℕ
  /-- Number of evaluations authorized by server `0`. -/
  allowed : ℕ := 0
  /-- Number of blinded requests answered by server `0`. -/
  used : ℕ := 0
  /-- Outgoing server response `b = k • a`, if present. -/
  serverResp : Option (List Bool) := none
  /-- Active honest-client session awaiting response delivery. -/
  clientPending : Option ClientSession := none
  /-- Most recent honest-client digest ready for `poll`. -/
  clientReady : Option ℕ := none

/-- Query `oprfRO` as party `i` inside `oprfHybrid`. -/
@[expose] def callRO {F : DecodablePrimeOrderGroupFamily} (i : Fin 2) (q : OPRFROQuery F) :
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) (Option OPRFROValue) :=
  ProbOracleComp.query (spec := partySpec 2 (OPRFROQuery F) OPRFROValue) (i, q)

/-- Shared server-wire admission predicate for `deliverToServer a` across `oprfHybridHandle` and
`simHandleNet`: requires server `0` honest, `used < allowed`, valid non-identity
`F.isElem (desc, a)` and `a != F.encode desc 0`, and (when client `1` is honest) no prior
`serverResp` with `a` matching the pending blinded word. -/
@[expose] def allowDeliverToServer (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (desc : F.Desc) (used allowed : ℕ) (serverResp blinded : Option (List Bool))
    (a : List Bool) : Bool :=
  let authOk : Bool := if (1 : Fin 2) ∈ C then true else serverResp.isNone && (blinded == some a)
  decide ((0 : Fin 2) ∉ C) && decide (used < allowed) && authOk &&
    F.isElem (desc, a) && (a != F.encode desc 0)

/-- Shared client-wire admission predicate for `deliverToClient b` across `oprfHybridHandle` and
`simHandleNet`: requires client `1` honest, valid non-identity `F.isElem (desc, b)` and
`b != F.encode desc 0`, and (when server `0` is honest) `b` matching `serverResp`. -/
@[expose] def allowDeliverToClient (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (desc : F.Desc) (serverResp : Option (List Bool)) (b : List Bool) : Bool :=
  let authOk : Bool := if (0 : Fin 2) ∈ C then true else serverResp == some b
  decide ((1 : Fin 2) ∉ C) && authOk && F.isElem (desc, b) && (b != F.encode desc 0)

/-- Explicit transition handler of `oprfHybrid F gen` on `OPRFProtoState F`. -/
@[expose] noncomputable def oprfHybridHandle (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (q : (Fin 2 × OPRFInput) ⊕ OPRFNetQ) (s : OPRFProtoState F) :
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue)
      (protocolSpec 2 OPRFInput (OPRFOutput F.Desc) OPRFNetQ (OPRFNetR F.Desc) q ×
        OPRFProtoState F) :=
  match q with
  | .inl (i, x) =>
    if i = 0 then
      if (0 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .params => pure (some (.params s.desc), s)
        | .allow => pure (none, { s with allowed := s.allowed + 1 })
        | .serverEval inp =>
          if s.key % F.order s.desc == 0 then pure (none, s)
          else do
            let hOpt ← callRO 0 (.hashGroup s.desc inp)
            let u := F.smul (s.desc, s.key, extractGroupElem hOpt)
            let yOpt ← callRO 0 (.hashOut inp u)
            return (some (.value (extractDigest yOpt)), s)
        | .eval _ | .poll => pure (none, s)
    else
      if (1 : Fin 2) ∈ C then pure (none, s)
      else match x with
        | .params => pure (some (.params s.desc), s)
        | .eval inp => match s.clientPending with
          | none => do
            let hOpt ← callRO 1 (.hashGroup s.desc inp)
            let r ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order s.desc))ˣ)
            let sc := UnitScalar.ofUnit r
            let a := blindWord F s.desc sc (extractGroupElem hOpt)
            return (none, { s with
              clientPending := some { input := inp, blind := sc, blindedMsg := a }
              clientReady := none })
          | some _ => pure (none, s)
        | .poll => pure (s.clientReady.map .value, s)
        | .serverEval _ | .allow => pure (none, s)
  | .inr netQ => match netQ with
    | .readParams => pure (.params s.desc, s)
    | .readBlinded => pure (.msg (s.clientPending.map (·.blindedMsg)), s)
    | .readResponse => pure (.msg s.serverResp, s)
    | .deliverToServer a =>
      if s.key % F.order s.desc != 0 &&
          allowDeliverToServer F C s.desc s.used s.allowed s.serverResp
            (s.clientPending.map (·.blindedMsg)) a then
        pure (.ack, { s with
          serverResp := some (F.smul (s.desc, s.key, a)), used := s.used + 1 })
      else pure (.ack, s)
    | .deliverToClient b => match s.clientPending with
      | some sess =>
        if allowDeliverToClient F C s.desc s.serverResp b then do
          let yOpt ← callRO 1 (.hashOut sess.input (unblindWord F s.desc sess.blind b))
          let resp' := if (0 : Fin 2) ∈ C then s.serverResp else none
          return (.ack, { s with
            serverResp := resp', clientPending := none, clientReady := some (extractDigest yOpt) })
        else pure (.ack, s)
      | none => pure (.ack, s)

/-- Two-party Hashed-DH (`2HashDH`) OPRF hybrid protocol in the `fro`-hybrid model. -/
@[expose] noncomputable def oprfHybrid (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) :
    HybridProtocol 2 OPRFInput (OPRFOutput F.Desc) OPRFNetQ (OPRFNetR F.Desc)
      (OPRFROQuery F) OPRFROValue := fun κ C => {
  State := OPRFProtoState F
  init := do
    let d ← gen κ
    let k ← ProbComp.uniform (ZMod (F.order d))ˣ
    return { desc := d, key := (k : ZMod (F.order d)).val }
  handle q s := oprfHybridHandle F C q s }

/-- Composed real-world Hashed-DH OPRF protocol `oprfHybrid^oprfRO`. -/
@[expose] noncomputable def oprfReal (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) :
    Protocol 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) :=
  compose (oprfHybrid F gen) (oprfRO F outBits).toProtocol

/-! ### Honest-run correctness of `oprfHybridHandle` -/

/-- Stateless random-oracle answerer for `oprfHybridHandle` induced by functions `H₁` and `H₂`. -/
@[expose] noncomputable def fixedOPRFRO (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ) :
    (q : Fin 2 × OPRFROQuery F) → Unit → PMF (Option OPRFROValue × Unit) :=
  fun (_, q) _ =>
    PMF.pure (some (match q with
      | .hashGroup d x => .groupElem (F.encode d (H₁ d x))
      | .hashOut x w => .digest (H₂ x w)), ())

/-- Honest-run sequence of `oprfHybridHandle` under `C = ∅`: server `allow`, client `eval x`,
`readBlinded`, `deliverToServer`, `readResponse`, `deliverToClient`, and client `poll`. -/
@[expose] noncomputable def oprfHonestRun (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (s : OPRFProtoState F) :
    ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue)
      (Option (OPRFOutput F.Desc) × OPRFProtoState F) := do
  let (_, s₁) ← oprfHybridHandle F ∅ (.inl (0, .allow)) s
  let (_, s₂) ← oprfHybridHandle F ∅ (.inl (1, .eval x)) s₁
  let (rB, s₃) ← oprfHybridHandle F ∅ (.inr .readBlinded) s₂
  match (rB : OPRFNetR F.Desc) with
  | OPRFNetR.msg (some a) =>
    let (_, s₄) ← oprfHybridHandle F ∅ (.inr (.deliverToServer a)) s₃
    let (rR, s₅) ← oprfHybridHandle F ∅ (.inr .readResponse) s₄
    match (rR : OPRFNetR F.Desc) with
    | OPRFNetR.msg (some b) =>
      let (_, s₆) ← oprfHybridHandle F ∅ (.inr (.deliverToClient b)) s₅
      oprfHybridHandle F ∅ (.inl (1, .poll)) s₆
    | _ => pure (none, s₅)
  | _ => pure (none, s₃)

/-- A nonzero residue in `ZMod (F.order d)` has nonzero remainder modulo `F.order d`. -/
theorem mod_order_ne_zero_of_ne_zero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {k : ℕ}
    (hk : (k : ZMod (F.order d)) ≠ 0) : k % F.order d ≠ 0 :=
  fun h => hk ((ZMod.natCast_eq_zero_iff k (F.order d)).mpr (Nat.dvd_of_mod_eq_zero h))

/-- Blinding a nonzero group element by a unit scalar never yields the encoded identity. -/
theorem blindWord_ne_encode_zero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) {h : F.Carrier d} (hh : h ≠ 0) :
    blindWord F d (UnitScalar.ofUnit r) (F.encode d h) ≠ F.encode d 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [blindWord_ofUnit_encode, Units.smul_def]
  exact fun heq => hh ((smul_eq_zero.mp (F.encode_injective d heq)).resolve_left r.ne_zero)

/-- Multiplying a blinded nonzero group element by a nonzero key never yields the identity. -/
theorem smul_blindWord_ne_encode_zero (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {k : ℕ} (hk : (k : ZMod (F.order d)) ≠ 0) (r : (ZMod (F.order d))ˣ) {h : F.Carrier d}
    (hh : h ≠ 0) :
    F.smul (d, k, blindWord F d (UnitScalar.ofUnit r) (F.encode d h)) ≠ F.encode d 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [blindWord_ofUnit_encode, F.smul_encode, Units.smul_def]
  exact fun heq => hh ((smul_eq_zero.mp
    ((smul_eq_zero.mp (F.encode_injective d heq)).resolve_left hk)).resolve_left r.ne_zero)

/-- Honest-run correctness of `oprfHybridHandle` under `C = ∅`: against any deterministic oracle
`(H₁, H₂)` with `H₁ s.desc x ≠ 0`, running `allow`, `eval x`, `readBlinded`, `deliverToServer`,
`readResponse`, `deliverToClient`, and `poll` from an idle honest state with nonzero server key
`(s.key : ZMod (F.order s.desc)) ≠ 0` and `s.used ≤ s.allowed` returns
`some (.value (H₂ x (F.smul (s.desc, s.key, F.encode s.desc (H₁ s.desc x)))))` with probability
`1`, regardless of the client's blinding scalar. -/
theorem oprfHonestRun_eval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (x : List Bool) (s : OPRFProtoState F)
    (hkey : (s.key : ZMod (F.order s.desc)) ≠ 0) (hH1 : H₁ s.desc x ≠ 0)
    (hp : s.clientPending = none) (hr : s.serverResp = none) (hu : s.used ≤ s.allowed) :
    (ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂) (oprfHonestRun F x s) ()).map
        (fun ((out, _), _) => out) =
      PMF.pure (some (.value
        (H₂ x (F.smul (s.desc, s.key, F.encode s.desc (H₁ s.desc x)))))) := by
  let s₁ : OPRFProtoState F := { s with allowed := s.allowed + 1 }
  have hallow : oprfHybridHandle F ∅ (.inl (0, .allow)) s = pure (none, s₁) := by
    simp [oprfHybridHandle, s₁]
  have heval : ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂)
      (oprfHybridHandle F ∅ (.inl (1, .eval x)) s₁) () =
      (ProbComp.eval (ProbComp.uniform (ZMod (F.order s.desc))ˣ)).bind fun r =>
        PMF.pure ((none, { s₁ with
          clientPending := some {
            input := x
            blind := UnitScalar.ofUnit r
            blindedMsg :=
              blindWord F s.desc (UnitScalar.ofUnit r) (F.encode s.desc (H₁ s.desc x))
          }
          clientReady := none }), ()) := by
    simp only [oprfHybridHandle, s₁, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
      Finset.notMem_empty, hp, callRO, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, fixedOPRFRO, PMF.pure_bind, extractGroupElem,
      ProbOracleComp.runWith_sample, PMF.bind_map, ProbOracleComp.runWith_pure]
    rfl
  unfold oprfHonestRun
  rw [hallow]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind, heval,
    PMF.bind_bind, PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  have ha := isElem_blindWord F s.desc (.ofUnit r) (F.isElem_encode s.desc (H₁ s.desc x))
  have hb : F.isElem (s.desc, F.smul (s.desc, s.key,
      blindWord F s.desc (.ofUnit r) (F.encode s.desc (H₁ s.desc x)))) = true :=
    isElem_blindWord F s.desc ⟨s.key, 0⟩ ha
  simp [oprfHybridHandle, allowDeliverToServer, allowDeliverToClient, s₁,
    mod_order_ne_zero_of_ne_zero F s.desc hkey, hr, Nat.lt_succ_of_le hu, ha,
    blindWord_ne_encode_zero F s.desc r hH1, hb,
    smul_blindWord_ne_encode_zero F s.desc hkey r hH1, callRO, fixedOPRFRO,
    unblindWord_smul_blindWord F s.desc s.key r (H₁ s.desc x), extractDigest,
    -blindWord_ofUnit_encode, -unblindWord_ofUnit_encode]

/-- Honest-run agreement with `serverEval`: under `C = ∅`, an honest oblivious evaluation of `x`
with `H₁ s.desc x ≠ 0` returns the exact same output distribution as direct server evaluation
`serverEval x` (evaluating the OPRF when `(s.key : ZMod (F.order s.desc)) ≠ 0`, and failing closed
to `PMF.pure none` on both sides otherwise). -/
theorem oprfHonestRun_eq_serverEval (F : DecodablePrimeOrderGroupFamily)
    (H₁ : (d : F.Desc) → List Bool → F.Carrier d) (H₂ : List Bool → List Bool → ℕ)
    (x : List Bool) (s : OPRFProtoState F)
    (hH1 : H₁ s.desc x ≠ 0)
    (hp : s.clientPending = none) (hr : s.serverResp = none) (hu : s.used ≤ s.allowed) :
    (ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂) (oprfHonestRun F x s) ()).map
        (fun ((out, _), _) => out) =
      (ProbOracleComp.runWith (fixedOPRFRO F H₁ H₂)
        (oprfHybridHandle F ∅ (.inl (0, .serverEval x)) s) ()).map
        (fun ((out, _), _) => out) := by
  by_cases hkey : (s.key : ZMod (F.order s.desc)) = 0
  · have hmod : s.key % F.order s.desc = 0 :=
      Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff s.key (F.order s.desc)).mp hkey)
    simp only [oprfHonestRun, oprfHybridHandle, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Finset.notMem_empty, ↓reduceIte, hp, hr, hmod, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, beq_self_eq_true, callRO, fixedOPRFRO, extractGroupElem,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map,
      PMF.bind_const, Option.map_some]
  · rw [oprfHonestRun_eval F H₁ H₂ x s hkey hH1 hp hr hu]
    simp [oprfHybridHandle, mod_order_ne_zero_of_ne_zero F s.desc hkey, callRO, fixedOPRFRO,
      extractGroupElem, extractDigest]

/-! ### Protocol call budgets -/

/-- `oprfHybrid F gen` has polynomial call budget `pGen + 2` when `gen` has budget `pGen`. -/
theorem oprfHybrid_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} {pGen : Polynomial ℕ}
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (oprfHybrid F gen).PolyBounded (pGen + Polynomial.C 2) := fun κ C => by
  rw [Polynomial.eval_add, Polynomial.eval_C]
  refine ⟨((hgen κ).bind fun d =>
      (ProbComp.isQueryBounded_uniform (ZMod (F.order d))ˣ).bind_pure).mono (by omega),
    fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | netQ
  · by_cases hi : i = 0
    · by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h0, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ _
      · cases x with
        | serverEval inp =>
          simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h0, ↓reduceIte, callRO]
          split_ifs
          · exact OracleComp.IsCostBounded.pure _ _
          · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
              (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure).mono (by omega)
        | params | allow | eval _ | poll =>
          simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h0, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h1, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ _
      · cases x with
        | eval inp =>
          simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h1, ↓reduceIte, callRO]
          cases s.clientPending with
          | none =>
            exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
              (Machine.isQueryBounded_sample
                (ProbComp.isQueryBounded_uniform (ZMod (F.order s.desc))ˣ)).bind_pure).mono
              (by omega)
          | some _ => exact OracleComp.IsCostBounded.pure _ _
        | params | poll | serverEval _ | allow =>
          simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h1, ↓reduceIte]
          exact OracleComp.IsCostBounded.pure _ _
  · cases netQ with
    | readParams | readBlinded | readResponse => exact OracleComp.IsCostBounded.pure _ _
    | deliverToServer a =>
      dsimp only [oprfHybrid, StateT.run, oprfHybridHandle]
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverToClient b =>
      dsimp only [oprfHybrid, StateT.run, oprfHybridHandle]
      cases s.clientPending with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some sess =>
        dsimp only [callRO]; split_ifs
        all_goals first
          | exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind_pure.mono (by omega)
          | exact .pure _ _

/-- `oprfReal F gen outBits` has polynomial call budget whenever `gen` does. -/
theorem oprfReal_polyBounded (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} {pGen : Polynomial ℕ} (outBits : ℕ → ℕ)
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (oprfReal F gen outBits).PolyBounded ((pGen + Polynomial.C 2 + 1) * (1 + 1) + 1) :=
  compose_polyBounded (oprfHybrid_polyBounded F hgen) (oprfRO_polyBounded F outBits)

-- Guard witness: `oprfHybrid.init` always samples a nonzero key `1 ≤ s.key < F.order s.desc`.
private example (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) {s : OPRFProtoState F}
    (hs : s ∈ ((oprfHybrid F gen κ C).init).eval.support) :
    1 ≤ s.key ∧ s.key < F.order s.desc := by
  change s ∈ (do
    let d ← gen κ
    let k ← ProbComp.uniform (ZMod (F.order d))ˣ
    return ({ desc := d, key := (k : ZMod (F.order d)).val } : OPRFProtoState F)).eval.support at hs
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨d, -, k, -, rfl⟩ := hs
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  exact ⟨Nat.pos_of_ne_zero (fun h => k.ne_zero ((ZMod.val_eq_zero _).mp h)), ZMod.val_lt _⟩

-- Guard witnesses: `allowDeliverToServer` rejects identity `F.encode d 0` under `C = {1}` even
-- when tickets remain, and `allowDeliverToClient` rejects identity `F.encode d 0` under `C = {0}`.
private example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    allowDeliverToServer F {1} d 0 1 none none (F.encode d 0) = false ∧
    allowDeliverToClient F {0} d none (F.encode d 0) = false := by
  simp [allowDeliverToServer, allowDeliverToClient]

-- Guard witnesses: `oprfHybridHandle` fails closed on a zero-key state for both `serverEval`
-- (under `C = ∅`) and `deliverToServer` with a valid non-identity generator word (under `C = {1}`).
private example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (inp : List Bool) :
    let s0 : OPRFProtoState F := { desc := d, key := 0, allowed := 1 }
    oprfHybridHandle F ∅ (.inl (0, .serverEval inp)) s0 = pure (none, s0) ∧
    oprfHybridHandle F {1} (.inr (.deliverToServer (F.encode d (F.generator d)))) s0 =
      pure (.ack, s0) := by
  simp [oprfHybridHandle]

end Cslib.Crypto.Protocols.UC.OPRF
