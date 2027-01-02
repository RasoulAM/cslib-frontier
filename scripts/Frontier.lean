/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (contributor tools)

import Lean.Data.Json

/-!
# Frontier contributor CLI

Run `./frontier` from a source checkout. Only Lean's distribution is needed to explore the
roadmap. GitHub queries read public project data. Nothing here posts, assigns or queues work.
-/

open Lean

namespace Frontier

private def repo := "https://github.com/cslib-community/cslib-frontier"

private def help := "Frontier · choose where to start

  Read a proof     README.md walks through a six-row SQL join.
  Suggest a result https://github.com/cslib-community/cslib-frontier/issues/new/choose
  Ask for help     https://github.com/cslib-community/cslib-frontier/issues/23161

  ./frontier doctor                         Check tools and the pinned Lean version
  ./frontier opportunities [WORDS]          Search the local roadmap, e.g. matching
  ./frontier opportunities --open [WORDS]   Show entries linked to open issues
  ./frontier issues [WORDS]                 Search all open issue titles
  ./frontier status NUMBER [--thread]       Inspect ownership, comments and submitted reviews
  ./frontier conflicts PATH ...             Look for open PRs touching files or directories
  ./frontier maintenance [WORDS]            Find PRs needing a closer look
                                            Add --author LOGIN for one contributor
  ./frontier claim NUMBER SESSION SCOPE     Draft an issue ownership message
  ./frontier handoff NUMBER SESSION NEXT    Draft a progress note without releasing work
  ./frontier release PR SESSION REASON      Draft the author’s RELEASED record
  ./frontier evaluate < cases.json          Compare reviews on the same labelled cases

  From trusted main with write access
  ./frontier tender --actions [--pr PR]     Get the full coordinator report, including holds
  ./frontier tender --help                  All tender_report.py options and native output

Add --json for machine-readable results. Live GitHub lookups use gh.
All commands are read-only. Check live discussions and inline reviews before taking work.
For local checks see scripts/pr_coach.py --check and scripts/pr_preflight.py --help.
See manual/workflows/contributing.md for examples and the JSON contract."

private def run (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} exited with {out.exitCode}. {out.stderr.trimAscii}"
  return out.stdout.trimAscii.toString

private def field {α : Type} [FromJson α] (j : Json) (name : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α name)

/-- Keep terminal previews on one line and strip directional controls. JSON retains the source. -/
private def clean (s : String) : String := s.map fun c =>
  let n := c.toNat
  if n < 32 || (127 ≤ n && n ≤ 159) || n == 0x061C || n == 0x200E || n == 0x200F ||
      (0x202A ≤ n && n ≤ 0x202E) || (0x2066 ≤ n && n ≤ 0x2069) then ' ' else c

private def excerpt (s : String) (limit : Nat) : String :=
  clean (s.take limit).toString ++ if s.length > limit then "…" else ""

private def plural (n : Nat) (word : String) : String :=
  s!"{n} {word}" ++ if n == 1 then "" else "s"

private def matchCount (n : Nat) : String :=
  if n == 1 then "1 match" else s!"{n} matches"

private def emit (json : Bool) (cmd : String) (data : Json) (display : String) : IO Unit := do
  if json then
    IO.println (Json.mkObj [("schema", toJson 1), ("command", toJson cmd), ("data", data)]).compress
  else
    IO.println display

private def doctor (json : Bool) : IO UInt32 := do
  let pin := (← IO.FS.readFile "lean-toolchain").trimAscii.toString
  let ok := pin == "leanprover/lean4:v" ++ Lean.versionString
  let mut lines := #[s!"Lean {Lean.versionString} · checkout requests {pin}"]
  if !ok then lines := lines.push "Check your elan override before building proofs."
  let mut tools := #[]
  for (name, purpose) in [("git", "branches and handoffs"), ("lake", "building proofs"),
      ("gh", "live GitHub lookups"), ("python3", "tender reports and repository checks")] do
    let version ← try pure <| ((← run name #["--version"]).splitOn "\n").head?
                  catch _ => pure none
    tools := tools.push (name, toJson version)
    lines := lines.push s!"  {version.getD s!"Missing {name}"} · {purpose}"
  lines := lines.push "Try ./frontier opportunities matching or read the getting started guide."
  emit json "doctor" (.mkObj [("pin", toJson pin), ("lean", toJson Lean.versionString),
    ("matches", toJson ok), ("tools", .mkObj tools.toList)]) (String.intercalate "\n" lines.toList)
  return if ok then 0 else 1

private def matchesAll (terms : List String) (s : String) : Bool :=
  terms.all fun t => s.toLower.contains t.toLower

/-- Only fixed read queries go to GitHub. Paths and words stay local. -/
private def query (body : String) (args : Array String) : IO Json := do
  let raw ← try run "gh" (#["api", "--hostname", "github.com", "graphql", "-f",
    "query=" ++ body] ++ args)
    catch e => throw <| IO.userError s!"GitHub lookup failed. Check gh auth status.\n{e}"
  return ← IO.ofExcept (Json.parse raw)

private def repository (response : Json) : IO Json := do
  if (response.getObjVal? "errors").isOk then
    throw <| IO.userError "GitHub returned an incomplete response. Retry the lookup."
  let data : Json ← field response "data"
  field data "repository"

/-- Check the complete, paginated list before reporting any matches. -/
private def openItems (key body : String) : IO (Array Json) := do
  let result ← query body #["--paginate", "--slurp"]
  let mut seen : Std.HashSet Nat := {}
  let mut items := #[]
  let mut total := 0
  let mut more := true
  for page in ← IO.ofExcept result.getArr? do
    let data : Json ← field (← repository page) key
    let nodes : Array Json ← field data "nodes"
    let info : Json ← field data "pageInfo"
    let size : Nat ← field data "totalCount"
    if !more || (!seen.isEmpty && total != size) then
      throw <| IO.userError "List changed during pagination. Retry the lookup."
    total := size
    more ← field info "hasNextPage"
    for item in nodes do
      let n : Nat ← field item "number"
      if seen.contains n then throw <| IO.userError "Duplicate item in scan. Retry the lookup."
      seen := seen.insert n
      items := items.push item
  if more || items.size != total then
    throw <| IO.userError "Incomplete list. Retry the lookup."
  return items

private def openIssues : IO (Array Json) :=
  openItems "issues" "query($endCursor:String) {
    repository(owner:\"cslib-community\",name:\"cslib-frontier\") {
      issues(first:100,after:$endCursor,states:OPEN,orderBy:{field:CREATED_AT,direction:ASC}) {
        totalCount pageInfo { hasNextPage endCursor }
        nodes { number title url updatedAt }
      }
    }
  }"

private def issues (json : Bool) (terms : List String) : IO Unit := do
  let items ← openIssues
  let mut rows := #[]
  let mut lines := #[]
  for item in items.reverse do
    let title : String ← field item "title"
    if !matchesAll terms title then continue
    rows := rows.push item
    if lines.size < 10 then
      let n : Nat ← field item "number"
      let url : String ← field item "url"
      lines := lines.push s!"  #{n} · {clean title}\n    {url}"
  let notice := "Open issues, newest first. Check ownership with ./frontier status NUMBER."
  let tail := if rows.size > lines.size then " · narrow the search or use --json for all" else ""
  emit json "issues" (.mkObj [("notice", toJson notice), ("scanned", toJson items.size),
      ("items", .arr rows)]) (String.intercalate "\n" <| [notice] ++ lines.toList ++
        [s!"{matchCount rows.size} across {plural items.size "open issue"}{tail}"])

private def opportunities (json : Bool) (terms : List String) (live : Bool) : IO Unit := do
  let mut active : Std.HashSet Nat := {}
  if live then
    for item in ← openIssues do
      active := active.insert (← field item "number" : Nat)
  let overview := terms.isEmpty && !live
  let dir : System.FilePath := "roadmap"
  let files : Array String := (← dir.readDir).map fun entry => entry.path.toString
  let mut rows := #[]
  let mut lines := #[]
  for path in files.qsort (· < ·) do
    if !path.endsWith ".md" then continue
    let before := rows.size
    let mut sectionName := ""
    let mut nextLine := 0
    let src := ((← IO.FS.readFile path).splitOn "\n").toArray
    for i in [:src.size] do
      if i < nextLine then continue
      let line := src[i]!
      if line.startsWith "#" then
        sectionName := (line.dropWhile (· == '#')).trimAscii.toString
      let bullet := line.startsWith "- **"
      if !bullet && !line.contains (repo ++ "/issues/") then continue
      -- Roadmap entries have one sentence per line. Issue links can be on later lines.
      let mut parts := #[line]
      for j in [i + 1:src.size] do
        if !bullet || !src[j]!.startsWith "  " then break
        parts := parts.push src[j]!.trimAscii.toString
      nextLine := i + parts.size
      let description := String.intercalate " " parts.toList
      let raw := ((description.drop 4).toString.splitOn "**").headD ""
      let heading := (sectionName.splitOn " ([#").headD sectionName
      let title := if bullet then (raw.dropSuffix ":").toString else heading
      if !matchesAll terms s!"{path} {sectionName} {description}" then continue
      let linked := ((description.splitOn (repo ++ "/issues/")).drop 1).filterMap fun part =>
        (part.takeWhile Char.isDigit).toString.toNat?
      let issues := linked.eraseDups.filter (fun n => !live || active.contains n)
      if live && issues.isEmpty then continue
      let location := s!"{path}:{i + 1}"
      let entry := Json.mkObj [("file", toJson path), ("line", toJson (i + 1)),
        ("section", toJson sectionName), ("title", toJson title), ("reference", toJson (!bullet)),
        ("description", toJson description), ("issues", toJson issues)]
      rows := rows.push entry
      if !overview && lines.size < 10 then
        let links := issues.map fun n => s!" · #{n}"
        let context := if bullet then clean heading else "related issue"
        lines := lines.push s!"  {clean title}{String.join links}\n    {location} · {context}"
    if overview && rows.size > before then
      lines := lines.push s!"  {path} · {rows.size - before} entries"
  let message := if live then "Open issues linked from the roadmap. Check claims and PRs first."
    else "Local roadmap directions. Linked issues may be closed. Try --open for a live check."
  let tail := if overview then "\nTry ./frontier opportunities matching"
    else if live && rows.isEmpty then "\nTry ./frontier issues to search beyond the roadmap."
    else if rows.isEmpty then "\nTry fewer words, or run ./frontier opportunities to see areas."
    else if rows.size > lines.size then " · narrow the search or use --json for all"
    else "\nUse ./frontier status NUMBER to check an issue."
  emit json "opportunities" (.mkObj [("notice", toJson message), ("openOnly", toJson live),
      ("items", .arr rows)])
    (String.intercalate "\n" <| [message] ++ lines.toList ++ [matchCount rows.size ++ tail])

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw <| IO.userError "Expected an issue or PR number."
  unless 0 < n && n < 2147483648 do throw <| IO.userError "Invalid GitHub number."
  return n

private def discussionFields := "id createdAt url body bodyText author { login }"
private def reviewFields := discussionFields ++ " state submittedAt commit { oid }"
private def itemFields := "title state url updatedAt body bodyText author { login }
  assignees(first:100) { totalCount nodes { login } }
  comments(first:100) { totalCount nodes { " ++ discussionFields ++ " } }"

private def itemQuery := "query($number:Int!) {
  repository(owner:\"cslib-community\",name:\"cslib-frontier\") {
    issueOrPullRequest(number:$number) {
      __typename
      ... on Issue { " ++ itemFields ++ "
        closedByPullRequestsReferences(first:10,includeClosedPrs:true) {
          totalCount nodes { url state }
        }
      }
      ... on PullRequest { " ++ itemFields ++ "
        headRefOid headRefName baseRefName baseRefOid isDraft
        reviews(first:100) { totalCount nodes { " ++ reviewFields ++ " } }
      }
    }
  }
}"

/-- Page one connection at a time. Avoid mixing a new PR head with an old discussion. -/
private def discussion (item : Json) (n : Nat) (key : String) : IO (Array Json) := do
  let first : Json ← field item key
  let count : Nat ← field first "totalCount"
  let nodes : Array Json ← field first "nodes"
  if nodes.size == count then return nodes
  let isPR := (← field item "__typename" : String) == "PullRequest"
  let kind := if isPR then "pullRequest" else "issue"
  let fields := if key == "reviews" then reviewFields else discussionFields
  let response ← query ("query($number:Int!, $endCursor:String) {
    repository(owner:\"cslib-community\",name:\"cslib-frontier\") { " ++ kind ++
      "(number:$number) { updatedAt " ++ (if isPR then "headRefOid " else "") ++ key ++
        "(first:100,after:$endCursor) { pageInfo { hasNextPage endCursor }
          nodes { " ++ fields ++ " }
        }
      }
    }
  }") #["-F", s!"number={n}", "--paginate", "--slurp"]
  let mut entries := #[]
  let mut seen : Std.HashSet String := {}
  for page in ← IO.ofExcept response.getArr? do
    let row : Json ← field (← repository page) kind
    if row.getObjValD "updatedAt" != item.getObjValD "updatedAt" ||
        row.getObjValD "headRefOid" != item.getObjValD "headRefOid" then
      throw <| IO.userError s!"#{n} changed during pagination. Retry the lookup."
    let conn : Json ← field row key
    for entry in (← field conn "nodes" : Array Json) do
      seen := seen.insert (← field entry "id" : String)
      entries := entries.push entry
  if seen.size != count || entries.size != count then
    throw <| IO.userError s!"Incomplete {key} for #{n}. Retry the lookup."
  return entries

private def loginOf (j : Json) : String :=
  (j.getObjValAs? String "login").toOption.getD "unknown"

private def status (json : Bool) (n : Nat) (thread : Bool) : IO Unit := do
  let root ← repository (← query itemQuery #["-F", s!"number={n}"])
  let item : Json ← field root "issueOrPullRequest"
  if item == .null then throw <| IO.userError s!"Cannot find #{n}."
  let title : String ← field item "title"
  let state : String ← field item "state"
  let url : String ← field item "url"
  let description : String ← field item "bodyText"
  let author := loginOf (← field item "author")
  let assigned : Json ← field item "assignees"
  let users : Array Json ← field assigned "nodes"
  let names := String.intercalate ", " (users.toList.map (clean ∘ loginOf))
  let mut lines := #[s!"#{n} · {state} · {clean title}", url,
    s!"Opened by {clean author} · assigned to {if users.isEmpty then "nobody" else names}",
    if thread then clean description else excerpt description 480]
  let pr := (← field item "__typename" : String) == "PullRequest"
  if pr then
    let base : String ← field item "baseRefName"
    let sha : String ← field item "headRefOid"
    let draft : Bool ← field item "isDraft"
    let branch : String ← field item "headRefName"
    lines := lines.push s!"{clean branch} → {clean base} · head {sha} · draft {draft}"
  else
    let refs : Json ← field item "closedByPullRequestsReferences"
    let total : Nat ← field refs "totalCount"
    let prs : Array Json ← field refs "nodes"
    lines := lines.push s!"Linked closing PRs ({prs.size} of {total})"
    for pr in prs do
      let link : String ← field pr "url"
      let prState : String ← field pr "state"
      lines := lines.push s!"  {prState} {link}"
  let mut result := item
  for key in (if pr then ["comments", "reviews"] else ["comments"]) do
    let nodes ← discussion item n key
    let visible := if thread then nodes else nodes.extract (nodes.size - 3) nodes.size
    lines := lines.push s!"{key} · {visible.size} of {nodes.size}"
    for entry in visible do
      let text : String ← field entry "bodyText"
      let link : String ← field entry "url"
      let user := loginOf (← field entry "author")
      let time : String ← field entry "createdAt"
      let mut label := ""
      if key == "reviews" then
        let decision : String ← field entry "state"
        let commit : Json ← field entry "commit"
        let oid := (commit.getObjValAs? String "oid").toOption.getD "unknown commit"
        label := s!" · {decision} at {oid}"
      let body := if thread then clean text else excerpt text 160
      lines := lines.push s!"  {time} · {clean user}{label} · {body}\n  {link}"
    result := result.setObjVal! key <| .mkObj [
      ("totalCount", toJson nodes.size), ("nodes", .arr nodes)]
  lines := lines.push "Check live discussion, inline threads and dependencies before acting."
  emit json "status" result (String.intercalate "\n" lines.toList)

private def openQuery (withFiles : Bool) : String :=
  "query($endCursor:String) {
    repository(owner:\"cslib-community\",name:\"cslib-frontier\") {
      pullRequests(first:40,after:$endCursor,states:OPEN,orderBy:{field:CREATED_AT,direction:ASC}) {
        totalCount pageInfo { hasNextPage endCursor }
        nodes { number title url headRefOid isDraft author { login } updatedAt " ++
        (if withFiles then "baseRefOid changedFiles files(first:100) { nodes { path } }"
         else "mergeable reviewDecision
           commits(last:1) { nodes { commit { statusCheckRollup { state } } } }") ++
        " }
      }
    }
  }"

private def reasons (pr : Json) : IO (Array String) := do
  let mergeable : String ← field pr "mergeable"
  let decision : Option String ← field pr "reviewDecision"
  let commits : Json ← field pr "commits"
  let nodes : Array Json ← field commits "nodes"
  let mut flags := #[]
  if mergeable == "CONFLICTING" then flags := flags.push "conflict"
  if decision == some "CHANGES_REQUESTED" then flags := flags.push "changes requested"
  for node in nodes do
    let commit : Json ← field node "commit"
    let checks : Json ← field commit "statusCheckRollup"
    if checks != .null then
      let state : String ← field checks "state"
      if state == "FAILURE" || state == "ERROR" then flags := flags.push "checks failed"
  return flags

/-- Large changes need a second, paginated lookup. Discard mixed revisions. -/
private def allFiles (pr : Json) : IO (Array Json) := do
  let n : Nat ← field pr "number"
  let head : String ← field pr "headRefOid"
  let base : String ← field pr "baseRefOid"
  let response ← query "query($number:Int!, $endCursor:String) {
    repository(owner:\"cslib-community\",name:\"cslib-frontier\") {
      pullRequest(number:$number) { state headRefOid baseRefOid
        files(first:100,after:$endCursor){ pageInfo{hasNextPage endCursor} nodes{path} }
      }
    }
  }" #["-F", s!"number={n}", "--paginate", "--slurp"]
  let mut entries := #[]
  for page in ← IO.ofExcept response.getArr? do
    let item : Json ← field (← repository page) "pullRequest"
    if (← field item "state" : String) != "OPEN" ||
        (← field item "headRefOid" : String) != head ||
        (← field item "baseRefOid" : String) != base then
      throw <| IO.userError s!"PR #{n} moved during the file scan. Retry the lookup."
    let files : Json ← field item "files"
    entries := entries ++ (← field files "nodes" : Array Json)
  return entries

private def overlap (pr : Json) (paths : List String) : IO (Array String × Bool) := do
  let count : Nat ← field pr "changedFiles"
  let files : Json ← field pr "files"
  if files == .null then return (#[], true)
  let first : Array Json ← field files "nodes"
  let nodes ← if first.size == count then pure first else allFiles pr
  let mut seen : Std.HashSet String := {}
  let mut hits := #[]
  for file in nodes do
    let name : String ← field file "path"
    seen := seen.insert name
    if paths.any (fun p => name == p || name.startsWith (p ++ "/")) then
      hits := hits.push name
  return (hits, seen.size != count)

private def normalizePath (s : String) : IO String := do
  let parts := ((s.splitOn "/").filter (fun p => p != "." && p != ""))
  if s.startsWith "/" || parts.isEmpty || parts.contains ".." then
    throw <| IO.userError "Use paths relative to the repository root."
  return String.intercalate "/" parts

private def inspectOpen (json : Bool) (cmd : String) (terms : List String)
    (byAuthor : Option String := none) : IO UInt32 := do
  let files := cmd == "conflicts"
  let filters ← if files then terms.mapM normalizePath else pure terms
  let prs ← openItems "pullRequests" (openQuery files)
  let total := prs.size
  let mut rows := #[]
  let mut missing := #[]
  let mut lines := #[]
  for pr in prs do
    let n : Nat ← field pr "number"
    let title : String ← field pr "title"
    let url : String ← field pr "url"
    let head : String ← field pr "headRefOid"
    let whenUpdated : String ← field pr "updatedAt"
    let draft : Bool ← field pr "isDraft"
    let author : Json ← field pr "author"
    let login := (author.getObjValAs? String "login").toOption
    if !files && (draft || !matchesAll filters title) then continue
    if let some wanted := byAuthor then
      if login.map String.toLower != some wanted.toLower then continue
    let (hits, truncated) ← if files then overlap pr filters else pure (← reasons pr, false)
    if truncated then missing := missing.push n
    if hits.isEmpty then continue
    rows := rows.push <| Json.mkObj [("number", toJson n), ("title", toJson title),
      ("url", toJson url), ("head", toJson head), ("author", toJson login),
      ("updatedAt", toJson whenUpdated), ("draft", toJson draft), ("matches", toJson hits)]
    let details := String.intercalate ", " ((hits.toList.take 4).map clean)
    let tail := if hits.size > 4 then s!" and {hits.size - 4} more (see --json)" else ""
    let who := clean (login.getD "unknown") ++ if draft then " · draft" else ""
    lines := lines.push s!"#{n} · {who} · {clean title}\n  {details}{tail}\n  {url}"
  let notice := if files then
      "Current paths only, including drafts. Also check issue claims and renames."
    else "Non-draft PRs with GitHub signals. Ask the author before intervening."
  let warning := if missing.isEmpty then "" else
    s!"\nIncomplete file lists. Check these PRs separately: {missing}"
  emit json cmd (.mkObj [("notice", toJson notice), ("scanned", toJson total),
      ("incomplete", toJson missing), ("items", .arr rows)])
    (String.intercalate "\n" ([notice] ++ lines.toList ++
      [s!"{matchCount rows.size} across {plural total "open PR"}{warning}"]))
  return if missing.isEmpty then 0 else 3

private def draftMessage (json : Bool) (cmd : String) (n : Nat) (session scope : String) :
    IO Unit := do
  unless 4 ≤ session.length && session.length ≤ 80 &&
      session.toList.head?.any Char.isAlphanum &&
      session.toList.all (fun c => c.isAlphanum || c == '-' || c == '_') &&
      !scope.trimAscii.isEmpty && clean scope == scope do
    throw <| IO.userError "Use a 4–80 character worker ID and a one-line description."
  let branch ← run "git" #["branch", "--show-current"]
  if branch.isEmpty || branch == "main" then
    throw <| IO.userError "Use your task branch to draft a message."
  let head ← run "git" #["rev-parse", "HEAD"]
  let message := s!"Worker ID: {session}\n" ++ if cmd == "claim" then
      s!"Owner: `{session}`\nI’m working on {scope} on branch `{branch}`."
    else if cmd == "release" then s!"RELEASED by={session} reason={scope}"
    else s!"Handoff on `{branch}` at `{head}`. Next step: {scope}"
  let url := if cmd == "release" then s!"{repo}/pull/{n}" else s!"{repo}/issues/{n}"
  emit json cmd (.mkObj [("url", toJson url), ("branch", toJson branch), ("head", toJson head),
    ("draft", toJson message), ("posted", toJson false)])
    s!"Draft only · review the thread and edit before posting.\n{url}\n\n{message}"

/-- Independent assessment of one workflow on a fixed case. -/
private structure Assessment where
  workflow : String
  caught : List String
  unnecessary : Nat
  deriving FromJson

private structure ReviewCase where
  caseId : String
  expected : List String
  runs : List Assessment
  deriving FromJson

private def distinctNames (xs : List String) : Bool :=
  xs.all (fun s => !s.trimAscii.isEmpty) && (Std.HashSet.ofList xs).size == xs.length

/-- Score already adjudicated, paired runs. Never infer defect labels from a verdict. -/
private def evaluate (json : Bool) : IO Unit := do
  let input ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let cases : List ReviewCase ← IO.ofExcept (fromJson? input)
  let first :: _ := cases | throw <| IO.userError "Provide at least one review case."
  let names := first.runs.map (·.workflow)
  unless !names.isEmpty && distinctNames names && distinctNames (cases.map (·.caseId)) do
    throw <| IO.userError "Use distinct case IDs and name each workflow once per case."
  let mut expected := 0
  let mut cleanCases := 0
  for c in cases do
    let runs := c.runs.map (·.workflow)
    unless distinctNames runs && runs.length == names.length && names.all runs.contains do
      throw <| IO.userError "Compare the same workflows on every case."
    unless distinctNames c.expected && c.runs.all (fun r =>
        distinctNames r.caught && r.caught.all c.expected.contains) do
      throw <| IO.userError "Use unique defect IDs. Every catch must match an expected defect."
    expected := expected + c.expected.length
    if c.expected.isEmpty then cleanCases := cleanCases + 1
  let mut rows := #[]
  let label := plural cases.length "paired case" ++ " · " ++ plural expected "known defect" ++
    " · " ++ plural cleanCases "clean case"
  let mut lines := #[label]
  for name in names do
    let mut caught := 0
    let mut unnecessary := 0
    let mut bounced := 0
    for c in cases do
      for r in c.runs do
        if r.workflow != name then continue
        caught := caught + r.caught.length
        unnecessary := unnecessary + r.unnecessary
        if c.expected.isEmpty && r.unnecessary > 0 then bounced := bounced + 1
    rows := rows.push (.mkObj [("workflow", toJson name), ("caught", toJson caught),
      ("missed", toJson (expected - caught)), ("unnecessary", toJson unnecessary),
      ("cleanCasesChallenged", toJson bounced)])
    lines := lines.push (s!"  {clean name} · {caught} caught · {expected - caught} missed · " ++
      plural unnecessary "unnecessary request" ++ " · " ++
      plural bounced "clean case" ++ " challenged")
  emit json "evaluate" (.mkObj [("cases", toJson cases.length), ("expected", toJson expected),
    ("cleanCases", toJson cleanCases), ("items", .arr rows)]) (String.intercalate "\n" lines.toList)

end Frontier

open Frontier in
/-- Run one read-only contributor command from the checkout root. -/
public def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  try
    -- Preserve the trusted coordinator tool's full interface, JSON, stderr and exit status.
    let forwarded := if args.head? == some "--json" then args.drop 1 ++ ["--json"] else args
    if let "tender" :: options := forwarded then
      let child ← IO.Process.spawn {
        cmd := "python3"
        args := #["-B", "scripts/tender_report.py"] ++ options.toArray }
      return ← child.wait
    let rest := args.erase "--json"
    if let "status" :: options := rest then
      let [n] := options.erase "--thread" | throw <| IO.userError "Use status NUMBER [--thread]."
      status json (← number n) (options.contains "--thread")
      return 0
    if let "opportunities" :: words := rest then
      let terms := words.erase "--open"
      if terms.any (·.startsWith "--") then
        throw <| IO.userError "Use ./frontier opportunities [--open] [WORDS]."
      opportunities json terms (words.contains "--open")
      return 0
    if let "maintenance" :: "--author" :: login :: words := rest then
      if login.isEmpty || (login :: words).any (·.startsWith "--") then
        throw <| IO.userError "Use ./frontier maintenance --author LOGIN [WORDS]."
      return ← inspectOpen json "maintenance" words (some login)
    if rest != ["--help"] && rest.any (·.startsWith "--") then
      throw <| IO.userError "Unknown or repeated flag. See ./frontier --help."
    match rest with
    | [] | ["help"] | ["--help"] | ["-h"] => emit json "help" (toJson help) help
    | ["doctor"] => return ← doctor json
    | ["evaluate"] => evaluate json
    | "issues" :: words => issues json words
    | "conflicts" :: p :: ps => return ← inspectOpen json "conflicts" (p :: ps)
    | "maintenance" :: words => return ← inspectOpen json "maintenance" words
    | [cmd, n, session, scope] =>
      unless ["claim", "handoff", "release"].contains cmd do
        throw <| IO.userError "Unknown command."
      draftMessage json cmd (← number n) session scope
    | _ => throw <| IO.userError "Check the arguments with ./frontier --help."
    return 0
  catch e =>
    IO.eprintln s!"frontier: {e}"
    return 2
