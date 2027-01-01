/-
Copyright (c) 2026–2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Lean.Data.Json
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMAdapter

/-!
# Nightly ML-KEM interoperability tests

The nightly `wycheproof` job checks encodings on 795 cases in the three pinned C2SP
`mlkem_{512,768,1024}_encaps_test.json` suites and runs 18 NIST ACVP cases. The combined
runner has a 15-minute timeout. `fetch_and_verify.py acvp-rfc --group mlkem` checks the two
NIST `internalProjection.json` files against the commit and SHA-256s in `acvp_rfc_pin.json`.
The third argument of this runner is the verified `gen-val/json-files` directory.

| Parameter set | keyGen AFT tcId | encapsulation AFT tcId | decapsulation VAL tcId |
| --- | --- | --- | --- |
| ML-KEM-512 | 2, 3 | 2, 3 | 76 (modified), 77 (valid) |
| ML-KEM-768 | 27, 28 | 27, 28 | 86 (valid), 87 (modified) |
| ML-KEM-1024 | 52, 53 | 52, 53 | 96 (valid), 97 (modified) |

FIPS 203 Algorithms 16–18 use the supplied `d, z` to check `ek, dk`, `ek, m` to check `c, k`,
and `dk, c` to check `k` (including NIST's implicit-rejection outputs). Each matrix entry
gets 840 bytes (Appendix B, Table 4). An incomplete expansion fails the case. The VAL files
give expanded keys without `d`, so we decode their fields and run the same decapsulation
transform as the compact-key adapter. These comparisons test interoperability on the listed cases.
-/

open Cslib.Crypto Cslib.Crypto.MLKEM Lean

namespace MLKEMHarness

def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

def parseHex (s : String) : List Byte :=
  let rec go : List Char → List Byte → List Byte
    | a :: b :: rest, acc =>
      let v := hexNibble a * 16 + hexNibble b
      go rest (⟨v % 256, Nat.mod_lt _ (by decide)⟩ :: acc)
    | _, acc => acc.reverse
  go s.toList []

def jStr (j : Json) (k : String) (d : String := "") : String :=
  (j.getObjValAs? String k).toOption.getD d

def jNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  (j.getObjValAs? Nat k).toOption.getD d

def jArr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a
  | _ => #[]

def jStrArr (j : Json) (k : String) : List String :=
  (jArr j k).toList.filterMap fun x => x.getStr?.toOption

def arrFB {n : Nat} (a : Array Byte) (ha : a.size = n) : FixedBytes n :=
  fun i => a[i.val]'(ha ▸ i.isLt)

private theorem arrFB_eq_ofListExact {n : Nat} (bs : List Byte) (hlen : bs.length = n) :
    arrFB bs.toArray (by simp [hlen]) = FixedBytes.ofListExact bs hlen := by
  funext i
  have h := congrArg (fun l => l[i.val]?) (FixedBytes.toList_ofListExact bs hlen)
  have hi : i.val < bs.length := hlen.symm ▸ i.isLt
  rw [FixedBytes.toList, List.getElem?_ofFn, dite_eq_left i.isLt, List.getElem?_eq_getElem hi] at h
  simpa [arrFB] using (Option.some.inj h).symm

/-- Array-backed FIPS 203 Section 7.2 encapsulation-key check (kernel-proved equal to
`checkEncapsKeyBytes`). -/
def fastCheckEncapsKeyBytes {P : Params} (h : P.IsStandard) (bytes : List Byte) : Bool :=
  if hlen : bytes.length = ekByteLength P h then
    let B := arrFB bytes.toArray (by simp [hlen])
    decide (∀ (i : Fin P.k) (j : Fin 256), rawCoefficient width12 (ekPolySlice h B i) j < 3329)
  else false

theorem fastCheckEncapsKeyBytes_eq {P : Params} (h : P.IsStandard) (bytes : List Byte) :
    fastCheckEncapsKeyBytes h bytes = checkEncapsKeyBytes h bytes := by
  unfold fastCheckEncapsKeyBytes checkEncapsKeyBytes decodeEncapsKeyBytes
  split_ifs with hlen
  · rw [arrFB_eq_ofListExact bytes hlen]
    unfold byteDecodeEncapsKeyFixed
    by_cases hv : IsValidEncapsKeyFixed h (FixedBytes.ofListExact bytes hlen)
    · have hr := (isValidEncapsKeyFixed_iff_raw_lt h _).mp hv
      simp [hv, hr]
    · have hr : ¬ ∀ (i : Fin P.k) (j : Fin 256),
          rawCoefficient width12 (ekPolySlice h (FixedBytes.ofListExact bytes hlen) i) j < 3329 :=
        fun h' => hv ((isValidEncapsKeyFixed_iff_raw_lt h _).mpr h')
      simp [hv, hr]
  · rfl

def runSuite (vdir fn prim : String) (P : Params) (hStd : P.IsStandard) : IO Json := do
  let t0 ← IO.monoMsNow
  let raw ← IO.FS.readFile s!"{vdir}/{fn}"
  let j ← match Json.parse raw with
    | .ok x => pure x
    | .error e => throw <| IO.userError e
  let mut runCnt : Nat := 0
  let mut validPass : Nat := 0
  let mut invalidPass : Nat := 0
  let mut fails : Array Json := #[]
  for g in jArr j "testGroups" do
    for tv in jArr g "tests" do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let ekBs := parseHex (jStr tv "ek")
      let cBs := parseHex (jStr tv "c")
      let ekOk := fastCheckEncapsKeyBytes hStd ekBs
      runCnt := runCnt + 1
      if res == "valid" then
        let cOk := (decodeCiphertextBytes hStd cBs).isSome
        if ekOk && cOk then
          validPass := validPass + 1
        else
          let recJ := Json.mkObj [
            ("suite", .str fn), ("tcId", .num tcId), ("result", .str res),
            ("flags", Json.arr (flags.map Json.str).toArray),
            ("lean_file", .str "CslibFrontier/Crypto/Protocols/KEM/MLKEM/ByteEncoding.lean"),
            ("lean_decl", .str "Cslib.Crypto.MLKEM.checkEncapsKeyBytes"),
            ("expected", .str "ekOk=true cOk=true"),
            ("actual", .str s!"ekOk={ekOk} cOk={cOk}")
          ]
          IO.println s!"  [FAIL] {fn} tcId={tcId} ({res}) ekOk={ekOk} cOk={cOk}"
          fails := fails.push recJ
      else
        -- invalid (ModulusOverflow or bad length): checkEncapsKeyBytes must return false
        if !ekOk then
          invalidPass := invalidPass + 1
        else
          let recJ := Json.mkObj [
            ("suite", .str fn), ("tcId", .num tcId), ("result", .str res),
            ("flags", Json.arr (flags.map Json.str).toArray),
            ("lean_file", .str "CslibFrontier/Crypto/Protocols/KEM/MLKEM/ByteEncoding.lean"),
            ("lean_decl", .str "Cslib.Crypto.MLKEM.checkEncapsKeyBytes"),
            ("expected", .str "false (ModulusOverflow)"),
            ("actual", .str "true")
          ]
          IO.println s!"  [FAIL] {fn} tcId={tcId} ({res}) flags={flags} accepted!"
          fails := fails.push recJ
  let t1 ← IO.monoMsNow
  IO.println (
    s!"[MLKEM] {fn}: run={runCnt} valid={validPass} invalid={invalidPass} " ++
    s!"fail={fails.size} ({t1 - t0} ms)")
  pure <| Json.mkObj [
    ("primitive", .str prim),
    ("suite", .str fn),
    ("vectors_run", .num runCnt),
    ("valid_pass", .num validPass),
    ("invalid_pass", .num invalidPass),
    ("acceptable_pass", .num 0),
    ("skipped", .num 0),
    ("failure_count", .num fails.size),
    ("elapsed_ms", .num (t1 - t0)),
    ("notes", .str (
      "Verifies FIPS 203 Section 7.2 checkEncapsKeyBytes " ++
      "(type + 12-bit < 3329 modulus check) and Section 7.3 decodeCiphertextBytes")),
    ("failures", Json.arr fails)
  ]

/-! NIST ACVP FIPS 203. The adapter exposes coefficient functions. Materialize them once
before a product or wire encoding would otherwise repeat expansion for every input bit.
The equations below check these evaluation choices against the library. -/

open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

-- Inline the vector binding at the call site so evaluation precedes the index lambda.
@[macro_inline] private def table {n : Nat} {α : Type} (f : Fin n → α) : Fin n → α :=
  let v := Vector.ofFn f
  fun i => v[i.val]

private theorem table_eq {n : Nat} {α : Type} (f : Fin n → α) : table f = f :=
  funext fun i => Vector.getElem_ofFn i.isLt

@[macro_inline] private def rows {k n : Nat} {α : Type} (f : Fin k → Fin n → α) :
    Fin k → Fin n → α :=
  let v := Vector.ofFn fun i => Vector.ofFn (f i)
  fun i j => v[i.val][j.val]

private theorem rows_eq {k n : Nat} {α : Type} (f : Fin k → Fin n → α) : rows f = f := by
  funext i j
  simp only [rows, Vector.getElem_ofFn]

private abbrev ExpandedKey (P : Params) :=
  MLKEMTransform.DecapsKey (PublicKey P) (SecretKey P) Seed32 Seed32

section ACVP

variable {P : Params} (h : P.IsStandard)

-- FIPS 203 Appendix B, Table 4 allows 280 three-byte draws per matrix entry.
private def matrixBytes := 840

private def oracles := fipsMLKEMByteOracles P h (matrixFromSeedPrefix matrixBytes P h)

-- Bind the entire digest before exposing the index function to the caller.
@[macro_inline] private def hashEK (ek : List Byte) : Seed32 :=
  FixedBytes.ofListExact (Keccak.sha3256 ek) (Keccak.length_sha3256 ek)

-- A single SHAKE256 call supplies every coefficient of a noise polynomial.
@[macro_inline] private def noise (P : Params) {k : Nat} (seed : Seed32) (η : NoiseWidth)
    (counter : Fin k → Byte) : Fin k → Fin P.n → ZMod P.q :=
  let samples := Vector.ofFn fun i =>
    cbdResidues P.n P.q η.val (Keccak.bytesToBitsLE (prf η seed (counter i)))
  fun i j => (samples[i.val].getD j.val 0 : ZMod P.q)

private def cachedOracles : MLKEMByteOracles P h :=
  let a : NoiseWidth := ⟨P.η₁, by rcases h with rfl | rfl | rfl <;> decide⟩
  let b : NoiseWidth := ⟨P.η₂, by rcases h with rfl | rfl | rfl <;> decide⟩
  have hk : 2 * P.k < 256 := by rcases h with rfl | rfl | rfl <;> decide
  let next := fun i : Fin P.k => (⟨P.k + i.val, by omega⟩ : Byte)
  { oracles h with
    expandKeyNoise := fun seed =>
      (noise P seed a (matrixIndexByte h), noise P seed a next)
    expandEncNoise := fun seed =>
      (noise P seed a (matrixIndexByte h), noise P seed b next,
        noise P seed b (fun _ : Fin 1 => ⟨2 * P.k, hk⟩) 0) }

private theorem cachedOracles_eq : cachedOracles h = oracles h := by
  simp only [cachedOracles, noise, Vector.getElem_ofFn]
  rfl

@[macro_inline] private def matrix (rho : Seed32) :
    Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q) :=
  let v := Vector.ofFn fun i => Vector.ofFn fun j =>
    let a := matrixAcceptedPrefix rho (matrixIndexByte h i) (matrixIndexByte h j) matrixBytes
    Vector.ofFn (invNttPoly h fun c => (a.getD c.val 0 : ZMod P.q))
  fun i j c => v[i.val][j.val][c.val]

private theorem matrix_eq (rho : Seed32) : matrix h rho = (oracles h).expandMatrix rho := by
  funext i j c
  simp only [matrix, Vector.getElem_ofFn]
  rfl

private def generate (seed : MLKEMSeed) : Option (List Byte × ExpandedKey P) := do
  let O := oracles h
  let (rho, sigma) := O.expandKeySeed seed.d
  guard (matrixFromSeedPrefixChecked matrixBytes h rho).isSome
  let (s, e) := (cachedOracles h).expandKeyNoise sigma
  let sk := rows s
  let pk := moduleLWEKeyGen (matrix h rho) sk (rows e)
  let ek := encodeEncapsKeyBytes h ⟨rows fun i => nttPoly h (pk.2 i), rho⟩
  return (ek, ⟨sk, pk, hashEK ek, seed.z⟩)

private theorem generate_eq (seed : MLKEMSeed) :
    generate h seed =
      if (matrixFromSeedPrefixChecked matrixBytes h ((oracles h).expandKeySeed seed.d).1).isSome
      then some (mlkemKeyGenInternal (oracles h) seed) else none := by
  simp only [generate, rows_eq, matrix_eq, cachedOracles_eq]
  split <;> simp_all only [guard, ↓reduceIte] <;> rfl

private theorem derive_eq (seed : MLKEMSeed) :
    (generate h seed).map (fun p => (p.1, encodeMLKEMSeed seed)) =
      (boundedMLKEMByteComponentKEM matrixBytes h).deriveKeyPair (encodeMLKEMSeed seed) := by
  rw [generate_eq, apply_ite (Option.map _)]
  simp only [oracles, boundedMLKEMByteComponentKEM, decodeMLKEMSeed_encode,
    Option.any_some, mlkemDeriveKeyPair, Option.map_some, Option.map_none]
  rfl

private def publicKey (ek : EncapsKey P) : PublicKey P :=
  (matrix h ek.rho, rows fun i => invNttPoly h (ek.t i))

private def encryptCached (pk : PublicKey P) (m : Fin P.n → Bool) (coins : Coins P) :
    Ciphertext P :=
  let (r, e₁, e₂) := coins
  let (u, v) := encrypt P pk m (rows r, rows e₁, table e₂)
  (rows u, table v)

private theorem encryptCached_eq (pk : PublicKey P) (m : Fin P.n → Bool) (coins : Coins P) :
    encryptCached pk m coins = encrypt P pk m coins := by
  simp only [encryptCached, rows_eq, table_eq, Prod.mk.eta]

private def encapsulate (ek : List Byte) (m : Seed32) : Option (List Byte × List Byte) :=
  if boundedMLKEMValidEK matrixBytes h ek then
    (decodeEncapsKeyBytes h ek).map fun key =>
      let O := oracles h
      let (k, r) := O.deriveKeyCoins m (hashEK ek)
      let ct := encryptCached (publicKey h key) (seed32ToMsgBits h m)
        ((cachedOracles h).expandEncNoise r)
      (encodeCiphertextBytes h ct, k.toList)
  else none

private theorem encapsulate_eq (ek : List Byte) (m : Seed32) :
    encapsulate h ek m = boundedMLKEMEncapsInternal matrixBytes h ek m := by
  simp only [encapsulate, encryptCached_eq, publicKey, matrix_eq, rows_eq, cachedOracles_eq]
  rfl

private def decapsulate (dk : ExpandedKey P) (ct : Ciphertext P) : List Byte :=
  let O := oracles h
  let m := table (decrypt P dk.sk (rows ct.1, table ct.2))
  let (k, r) := O.deriveKeyCoins (msgBitsToSeed32 h m) dk.pkHash
  if encryptCached dk.pk m ((cachedOracles h).expandEncNoise r) = ct
    then k.toList else Keccak.shake256 (dk.seed.toList ++ encodeCiphertextBytes h ct) 32

/-- ACVP supplies expanded keys. Execute the deterministic equation of the library transform
without evaluating the noncomputable random samplers in `toExplicitCoinPKE`. -/
private theorem decapsulate_eq [NeZero P.q] (dk : ExpandedKey P) (ct : Ciphertext P) :
    decapsulate h dk ct = MLKEMTransform.decapsWith (toExplicitCoinPKE P)
      (fun (m, hash) =>
        let (k, r) := (oracles h).deriveKeyCoins (msgBitsToSeed32 h m) hash
        (k.toList, (oracles h).expandEncNoise r))
      (fun (z, c) => ((oracles h).rejectKey z (encodeCiphertextBytes h c)).toList) dk ct := by
  rw [MLKEMTransform.decapsWith_eq (m' := decrypt P dk.sk ct) _ _ _ _ _ rfl]
  simp only [decapsulate, rows_eq, table_eq, Prod.mk.eta, encryptCached_eq, cachedOracles_eq]
  rw [oracles, fipsMLKEMByteOracles_rejectKey, FixedBytes.toList_ofListExact]
  rfl

/-- On keys generated from a seed, this computation agrees with bounded byte decapsulation. -/
private theorem decapsulate_seed_eq (seed : MLKEMSeed) (ct : Ciphertext P) :
    (generate h seed).map (fun p => decapsulate h p.2 ct) =
      (boundedMLKEMByteComponentKEM matrixBytes h).decaps (encodeMLKEMSeed seed)
        (encodeCiphertextBytes h ct) := by
  have : NeZero P.q := ⟨by rw [h.bounds.2.1]; decide⟩
  rw [generate_eq, apply_ite (Option.map _)]
  simp only [boundedMLKEMByteComponentKEM, decodeMLKEMSeed_encode, Option.any_some,
    Option.map_some, Option.map_none, decapsulate_eq, mlkemDecaps, decodeCiphertextBytes_encode,
    Option.bind_some]
  rfl

private def fixture (tv : Json) (name : String) (n : Nat) : Except String (List Byte) := do
  let .ok hex := tv.getObjValAs? String name | throw s!"missing or malformed {name}"
  unless hex.length == 2 * n && hex.toList.all Char.isHexDigit do
    throw s!"expected {n} bytes of hex in {name}"
  return parseHex hex

private def fixed (bs : List Byte) (n : Nat) : Except String (FixedBytes n) :=
  if hn : bs.length = n then .ok (arrFB bs.toArray (by simp [hn]))
  else .error s!"expected {n} bytes, got {bs.length}"

private def checkKeyGen (tv : Json) : Except String Unit := do
  let d ← fixture tv "d" 32
  let z ← fixture tv "z" 32
  let some seed := decodeMLKEMSeed (d ++ z) | throw "seed decoding failed"
  let some (ek, dk) := generate h seed | throw "incomplete key generation expansion"
  unless ek == (← fixture tv "ek" (ekByteLength P h)) do throw "ek mismatch"
  let sHat := rows fun i => polyToStandard h (nttPoly h (dk.sk i))
  let sk := (byteEncodeVector width12 P.k sHat).toList
  let expanded := sk ++ ek ++ dk.pkHash.toList ++ dk.seed.toList
  unless expanded == (← fixture tv "dk" (768 * P.k + 96)) do throw "expanded dk mismatch"

private def checkEncaps (tv : Json) : Except String Unit := do
  let ek ← fixture tv "ek" (ekByteLength P h)
  let m ← fixed (← fixture tv "m" 32) 32
  let some (ct, k) := encapsulate h ek m | throw "invalid ek or incomplete expansion"
  unless ct == (← fixture tv "c" (ciphertextByteLength P h)) do throw "c mismatch"
  unless k == (← fixture tv "k" 32) do throw "encapsulation k mismatch"

/-- ACVP VAL supplies `ByteEncode₁₂(ŝ) ‖ ek ‖ H(ek) ‖ z` instead of the compact seed.
Expand the embedded public key with the same bound as the encapsulator. -/
private def checkDecaps (tv : Json) : Except String Unit := do
  let dk ← fixture tv "dk" (768 * P.k + 96)
  let skLen := P.k * (32 * width12.val)
  let sk ← fixed (dk.take skLen) skLen
  let ek := (dk.drop skLen).take (ekByteLength P h)
  unless ek == (← fixture tv "ek" (ekByteLength P h)) do throw "embedded ek mismatch"
  let hash := hashEK ek
  let tail := dk.drop (skLen + ekByteLength P h)
  unless tail.take 32 == hash.toList do throw "embedded H(ek) mismatch"
  let z ← fixed (tail.drop 32) 32
  let some key := decodeEncapsKeyBytes h ek | throw "invalid embedded ek"
  unless (matrixFromSeedPrefixChecked matrixBytes h key.rho).isSome do
    throw "incomplete decapsulation expansion"
  let ctBytes ← fixture tv "c" (ciphertextByteLength P h)
  let some ct := decodeCiphertextBytes h ctBytes | throw "invalid ciphertext"
  let sHat := byteDecodeVector width12 P.k sk
  let s := rows fun i => invNttPoly h ((polyToStandard h).symm (sHat i))
  let k := decapsulate h ⟨s, publicKey h key, hash, z⟩ ct
  unless k == (← fixture tv "k" 32) do throw "decapsulation k mismatch"

end ACVP

private def projection (root mode : String) : IO Json := do
  let file := s!"{root}/ML-KEM-{mode}-FIPS203/internalProjection.json"
  let raw ← IO.FS.readFile file
  let .ok j := Json.parse raw | throw <| IO.userError s!"malformed JSON in {file}"
  unless jStr j "algorithm" == "ML-KEM" && jStr j "mode" == mode &&
      jStr j "revision" == "FIPS203" do
    throw <| IO.userError s!"unexpected ACVP projection in {file}"
  return j

/-- Drive the test from the required IDs. A deleted, duplicated or misplaced case fails. -/
private def runCases (j : Json) (name op : String) (first : Nat)
    (check : Json → Except String Unit) : IO Json := do
  let start ← IO.monoMsNow
  let suite := s!"ACVP {name} {op}"
  let testType := if op == "decapsulation" then "VAL" else "AFT"
  let groups := (jArr j "testGroups").toList.filter fun g =>
    jStr g "parameterSet" == name && jStr g "testType" == testType &&
      (op == "keyGen" || jStr g "function" == op)
  let ids := [first, first + 1]
  let mut fails := #[]
  for tcId in ids do
    let result : Except String Unit := do
      let [group] := groups | throw "missing or duplicate test group"
      let [tv] := (jArr group "tests").toList.filter (jNat · "tcId" == tcId)
        | throw "missing or duplicate test case"
      check tv
    if let .error msg := result then
      IO.println s!"  [FAIL] {suite} tcId={tcId} {msg}"
      fails := fails.push (Json.mkObj [
        ("suite", .str suite), ("tcId", .num tcId), ("actual", .str msg)])
  let elapsed := (← IO.monoMsNow) - start
  IO.println s!"[MLKEM] {suite} tcId={first},{first + 1} fail={fails.size} ({elapsed} ms)"
  return Json.mkObj [
    ("suite", .str suite), ("case_ids", toJson ids),
    ("vectors_run", .num ids.length), ("failure_count", .num fails.size),
    ("elapsed_ms", .num elapsed), ("failures", .arr fails)]

private def runACVP (kg ed : Json) {P : Params} (h : P.IsStandard)
    (firstAft firstVal : Nat) : IO (Array Json) := do
  let name := s!"ML-KEM-{256 * P.k}"
  return #[← runCases kg name "keyGen" firstAft (checkKeyGen h),
    ← runCases ed name "encapsulation" firstAft (checkEncaps h),
    ← runCases ed name "decapsulation" firstVal (checkDecaps h)]

end MLKEMHarness

def main (args : List String) : IO Unit := do
  let vdir := args.head?.getD "wycheproof/testvectors_v1"
  let outPath := (args.drop 1).head?.getD "mlkem_results.json"
  let mut reps : Array Json := #[]
  reps := reps.push <| ← MLKEMHarness.runSuite vdir
    "mlkem_512_encaps_test.json" "ML-KEM-512 (FIPS 203 §7.2/7.3)" mlkem512 (Or.inl rfl)
  reps := reps.push <| ← MLKEMHarness.runSuite vdir
    "mlkem_768_encaps_test.json" "ML-KEM-768 (FIPS 203 §7.2/7.3)" mlkem768 mlkem768_isStandard
  reps := reps.push <| ← MLKEMHarness.runSuite vdir
    "mlkem_1024_encaps_test.json" "ML-KEM-1024 (FIPS 203 §7.2/7.3)" mlkem1024 mlkem1024_isStandard
  let root := args[2]?.getD "acvp/gen-val/json-files"
  let kg ← MLKEMHarness.projection root "keyGen"
  let ed ← MLKEMHarness.projection root "encapDecap"
  let acvp := (← MLKEMHarness.runACVP kg ed mlkem512_isStandard 2 76) ++
    (← MLKEMHarness.runACVP kg ed mlkem768_isStandard 27 86) ++
    (← MLKEMHarness.runACVP kg ed mlkem1024_isStandard 52 96)
  IO.FS.writeFile outPath ((Json.arr (reps ++ acvp)).pretty ++ "\n")
  IO.println s!"Wrote {reps.size + acvp.size} ML-KEM reports to {outPath}"
  if acvp.any (fun r => MLKEMHarness.jNat r "failure_count" != 0) then
    throw <| IO.userError "ML-KEM ACVP vector failure"
