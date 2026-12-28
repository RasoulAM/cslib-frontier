import Lean.Data.Json
import CslibFrontier.Crypto.Computational.MLDSA.FIPS204

open Cslib.Crypto Cslib.Crypto.MLDSA.FIPS204 Lean

namespace MLDSAHarness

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

structure FailRec where
  suite : String
  tcId : Nat
  result : String
  flags : List String
  comment : String
  expected : String
  actual : String

def FailRec.toJson (r : FailRec) : Json :=
  Json.mkObj [
    ("suite", .str r.suite),
    ("tcId", .num r.tcId),
    ("result", .str r.result),
    ("flags", Json.arr (r.flags.map Json.str).toArray),
    ("comment", .str r.comment),
    ("lean_file", .str "CslibFrontier/Crypto/Computational/MLDSA/FIPS204/Verification.lean"),
    ("lean_decl", .str "Cslib.Crypto.MLDSA.FIPS204.verify"),
    ("expected", .str r.expected),
    ("actual", .str r.actual)
  ]

def runLevel (vdir fn prim : String) (lvl : MLDSA.FIPS204.Level)
    (maxValid : Nat := 1) (maxFullInvalid : Nat := 2) : IO Json := do
  let t0 ← IO.monoMsNow
  let raw ← IO.FS.readFile s!"{vdir}/{fn}"
  let j ← match Json.parse raw with
    | .ok x => pure x
    | .error e => throw <| IO.userError e
  let mut runCnt : Nat := 0
  let mut validPass : Nat := 0
  let mut invalidPass : Nat := 0
  let mut skipped : Nat := 0
  let mut fullValidDone : Nat := 0
  let mut fullInvalidDone : Nat := 0
  let mut fails : Array FailRec := #[]
  let mut seedCache : List (List Byte × Option (PublicMatrix lvl)) := []
  let expectedPkLen := 32 + 320 * lvl.params.k

  -- Sort testGroups descending by test count so top seed covers both valid and invalid vectors
  let groups := (jArr j "testGroups").qsort fun a b =>
    (jArr a "tests").size > (jArr b "tests").size

  for g in groups do
    let pkHex := jStr g "publicKey"
    let pkBs := parseHex pkHex
    let tests := jArr g "tests"
    for tv in tests do
      let tcId := jNat tv "tcId"
      let res := jStr tv "result"
      let flags := jStrArr tv "flags"
      let comment := jStr tv "comment"
      let msgBs := parseHex (jStr tv "msg")
      let ctxBs := parseHex (jStr tv "ctx")
      let sigBs := parseHex (jStr tv "sig")
      -- Fast path: invalid ctx/pkLen/sigDecode runs in O(ms) without expandA or matrix-vector mul
      if ctxBs.length > 255 || pkBs.length != expectedPkLen ||
          (sigDecode lvl sigBs).isNone then
        runCnt := runCnt + 1
        let out := verify lvl pkBs (Keccak.bytesToBitsLE msgBs) ctxBs sigBs
        if res == "valid" then
          if out == some true then validPass := validPass + 1
          else
            let f : FailRec := {
              suite := fn, tcId, result := res, flags, comment,
              expected := "some true", actual := s!"{out}"
            }
            IO.println (
              s!"  [FAIL] {fn} tcId={tcId} ({res}) flags={flags} " ++
              s!"comment={comment} | exp=some true | act={out}")
            fails := fails.push f
        else
          if out != some true then invalidPass := invalidPass + 1
          else
            let f : FailRec := {
              suite := fn, tcId, result := res, flags, comment,
              expected := "reject", actual := "some true"
            }
            IO.println (
              s!"  [FAIL] {fn} tcId={tcId} ({res}) flags={flags} " ++
              s!"comment={comment} | exp=reject | act=some true")
            fails := fails.push f
      else
        let needRun :=
          if res == "valid" then fullValidDone < maxValid
          else fullInvalidDone < maxFullInvalid
        if !needRun then
          skipped := skipped + 1
        else
          let seed := pkBs.take 32
          let matOpt ← match seedCache.find? (fun p => p.1 == seed) with
            | some (_, m) => pure m
            | none =>
              let ts0 ← IO.monoMsNow
              let m := expandA lvl seed
              let ts1 ← IO.monoMsNow
              IO.println (
                s!"  [MLDSA-SEED] {fn}: expandA seed #{seedCache.length + 1} " ++
                s!"took {ts1 - ts0} ms")
              seedCache := (seed, m) :: seedCache
              pure m
          let tv0 ← IO.monoMsNow
          runCnt := runCnt + 1
          let out := verifyWithExpansion lvl (fun _ => matOpt) pkBs
            (Keccak.bytesToBitsLE msgBs) ctxBs sigBs
          let tv1 ← IO.monoMsNow
          IO.println s!"  [MLDSA-FULL] {fn} tcId={tcId} ({res}) -> {out} ({tv1 - tv0} ms)"
          if res == "valid" then
            fullValidDone := fullValidDone + 1
            if out == some true then validPass := validPass + 1
            else
              let f : FailRec := {
                suite := fn, tcId, result := res, flags, comment,
                expected := "some true", actual := s!"{out}"
              }
              IO.println (
                s!"  [FAIL] {fn} tcId={tcId} ({res}) flags={flags} " ++
                s!"comment={comment} | exp=some true | act={out}")
              fails := fails.push f
          else
            fullInvalidDone := fullInvalidDone + 1
            if out != some true then invalidPass := invalidPass + 1
            else
              let f : FailRec := {
                suite := fn, tcId, result := res, flags, comment,
                expected := "reject", actual := "some true"
              }
              IO.println (
                s!"  [FAIL] {fn} tcId={tcId} ({res}) flags={flags} " ++
                s!"comment={comment} | exp=reject | act=some true")
              fails := fails.push f
  let t1 ← IO.monoMsNow
  IO.println (
    s!"[MLDSA] {fn}: run={runCnt} valid={validPass} invalid={invalidPass} " ++
    s!"skip={skipped} fail={fails.size} ({t1 - t0} ms)")
  pure <| Json.mkObj [
    ("primitive", .str prim),
    ("suite", .str fn),
    ("vectors_run", .num runCnt),
    ("valid_pass", .num validPass),
    ("invalid_pass", .num invalidPass),
    ("acceptable_pass", .num 0),
    ("skipped", .num skipped),
    ("failure_count", .num fails.size),
    ("elapsed_ms", .num (t1 - t0)),
    ("notes", .str (
      "Uses canonical MLDSA.FIPS204.verify / verifyWithExpansion with per-seed " ++
      s!"expandA memoization (maxValid={maxValid}, maxFullInvalid={maxFullInvalid}; " ++
      "all fast-reject invalid tests run across all groups)")),
    ("failures", Json.arr (fails.map FailRec.toJson))
  ]

end MLDSAHarness

def main (args : List String) : IO Unit := do
  let vdir := args.head?.getD "wycheproof/testvectors_v1"
  let outPath := (args.drop 1).head?.getD "mldsa_results.json"
  let maxValid := ((args.drop 2).head?.bind String.toNat?).getD 1
  let maxFullInvalid := ((args.drop 3).head?.bind String.toNat?).getD 2
  let mut reps : Array Json := #[]
  reps := reps.push <| ← MLDSAHarness.runLevel vdir
    "mldsa_44_verify_test.json" "ML-DSA-44 (FIPS 204)" .mlDSA44 maxValid maxFullInvalid
  reps := reps.push <| ← MLDSAHarness.runLevel vdir
    "mldsa_65_verify_test.json" "ML-DSA-65 (FIPS 204)" .mlDSA65 maxValid maxFullInvalid
  reps := reps.push <| ← MLDSAHarness.runLevel vdir
    "mldsa_87_verify_test.json" "ML-DSA-87 (FIPS 204)" .mlDSA87 maxValid maxFullInvalid
  IO.FS.writeFile outPath ((Json.arr reps).pretty ++ "\n")
  IO.println s!"Wrote {reps.size} ML-DSA reports to {outPath}"
