/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistSubckt
public import CslibFrontier.Languages.Electrical.NonlinearCircuit

/-!
# Netlist readers and circuit semantics with semiconductor device models

Defines the `.model` and device card types (`Cslib.Electrical.Text.ModelKind`,
`Cslib.Electrical.Text.ModelCard`, `Cslib.Electrical.Text.DeviceCard`), parsers for flat and
hierarchical netlists with diodes and level-1 MOSFETs (`Cslib.Electrical.Text.parseDevices`,
`Cslib.Electrical.Text.parseHierDevices`), validation checks (`Cslib.Electrical.Text.checkDevices`),
and the nonlinear circuit translation (`Cslib.Electrical.Text.ParsedDeviceNetlist.circuit`) over
ngspice's device laws (`CslibFrontier.Languages.Electrical.NonlinearCircuit`), without depending on
the netlist printer or certificate checker.

## The grammar, beyond the linear formats

* **Model cards** (§2.5 of [Vogt2026], p. 55): `.model name type params…`, where `type` is
  `D`, `NMOS` or `PMOS` (in either case) and each parameter is one word `key=value`, with the
  value in the reader's number format. Parameters may be enclosed in parentheses, attached to the
  type (`D(is=1e-14 n=1)`), separated (`D (is=1e-14 n=1)`), or omitted. Defaults:
  * `D`: `IS` (`10⁻¹⁴` A) and `N` (`1`) (§7.2.1, p. 134), with `N > 0` and `IS ≥ 0`;
  * `NMOS`, `PMOS`: `LEVEL` (`1`), `VTO` (`0` V), `KP` (`2·10⁻⁵` A/V²), `LAMBDA` (`0` 1/V) and
    `IS` (`10⁻¹⁴` A) (§7.6.2.5, pp. 163–164), with `KP, IS ≥ 0`.
  Unsupported types, levels, or parameters and repeated keys are rejected. Model names are compared
  up to case.
* **Diodes** (§7.2, p. 132): `Dname n+ n- model [area=value] [m=value]`, with positive area
  (default `1`) and multiplier (default `1`), referencing a `D` model.
* **MOSFETs** (§7.6.1, p. 159): `Mname nd ng ns nb model [w=value] [l=value] [m=value]`, with
  positive width and length (default `100 µm`, §11.1.5, p. 320) and multiplier (default `1`),
  referencing an `NMOS` or `PMOS` model.

Model and device lines may appear anywhere before `.end` outside `.subckt` definitions; the
remaining lines are read by `Cslib.Electrical.Text.parse` or `Cslib.Electrical.Text.parseHier`.
In `Cslib.Electrical.Text.parseHierDevices`, when the top level has a subcircuit call (`X`),
top-level device names and terminal nodes may not contain `.` (matching
`Cslib.Electrical.Text.checkDeck`).
Linear node numbers come first, followed by device-only node names in order of first appearance
(`Cslib.Electrical.Text.ParsedDeviceNetlist.nodeNames`). Temperature (`.temp`, `.options`) is not
modelled (nominal `27 °C`, `GMIN = 10⁻¹²`).

## Main definitions

* `Cslib.Electrical.Text.ModelKind`, `Cslib.Electrical.Text.ModelCard`,
  `Cslib.Electrical.Text.DeviceCard`: parsed model and device cards.
* `Cslib.Electrical.Text.ParsedDeviceNetlist`, `Cslib.Electrical.Text.parseDevices`,
  `Cslib.Electrical.Text.parseHierDevices`: flat and hierarchical device-netlist readers.
* `Cslib.Electrical.Text.ParsedDeviceNetlist.devicesOf`,
  `Cslib.Electrical.Text.ParsedDeviceNetlist.circuit`: resolved devices and nonlinear circuit.

## Main statements

* `Cslib.Electrical.Text.devices_dotFree_of_parseHierDevices`: when the grouped top-level linear
  deck has a subcircuit call, every parsed top-level device name and terminal node is dot-free.

## References

* [Vogt2026]: H. Vogt, G. Atkinson, D. Warning, P. Nenzi, *Ngspice User's Manual, Version 46*,
  March 31st, 2026: §2.5 (p. 55), §7.1 (p. 131), §7.2 (p. 132), §7.2.1 (p. 134), §7.6.1
  (p. 159), §7.6.2.5 (pp. 163–164), §11.1.5 (p. 320).
-/

public section

namespace Cslib.Electrical.Text

open Cslib.Electrical.Device

/-! ### Cards -/

/-- The model of a `.model` card, with every parameter resolved (given or default). -/
inductive ModelKind where
  /-- A diode model `D` with `IS` and `N`. -/
  | diode (is n : ℚ)
  /-- A level-1 MOSFET model `NMOS` or `PMOS` with `VTO`, `KP`, `LAMBDA` and `IS`. -/
  | mos1 (pol : Polarity) (vto kp lambda is : ℚ)
  deriving @[expose] DecidableEq

/-- A `.model` card. -/
structure ModelCard where
  /-- The model name. -/
  name : List Char
  /-- The model. -/
  kind : ModelKind
  deriving @[expose] DecidableEq

/-- A device line, with node and model names not yet resolved and every instance parameter
resolved (given or default). -/
inductive DeviceCard where
  /-- `Dname a c model area=… m=…`. -/
  | diode (name a c model : List Char) (area mult : ℚ)
  /-- `Mname d g s b model w=… l=… m=…`. -/
  | mos1 (name d g s b model : List Char) (w l mult : ℚ)
  deriving @[expose] DecidableEq

/-- The name of a device. -/
@[expose] def DeviceCard.name : DeviceCard → List Char
  | .diode n .. | .mos1 n .. => n

/-- The nodes of a device, in the order of its line. -/
@[expose] def DeviceCard.nodes : DeviceCard → List (List Char)
  | .diode _ a c .. => [a, c]
  | .mos1 _ d g s b .. => [d, g, s, b]

/-- The model name of a device. -/
@[expose] def DeviceCard.model : DeviceCard → List Char
  | .diode _ _ _ m .. | .mos1 _ _ _ _ _ m .. => m

/-- Whether a model's parameters are supported: `N > 0`, `IS ≥ 0`, `KP ≥ 0`. -/
@[expose] def ModelKind.valid : ModelKind → Bool
  | .diode is n => 0 ≤ is && 0 < n
  | .mos1 _ _ kp _ is => 0 ≤ kp && 0 ≤ is

/-- Whether a device's instance parameters are supported: all positive. -/
@[expose] def DeviceCard.valid : DeviceCard → Bool
  | .diode _ _ _ _ area mult => 0 < area && 0 < mult
  | .mos1 _ _ _ _ _ _ w l mult => 0 < w && 0 < l && 0 < mult

/-! ### Reading cards -/

/-- A parameter word `key=value`: the key in lower case and the value. -/
@[expose] def param? (w : List Char) : Option (List Char × ℚ) :=
  match w.span (· != '=') with
  | (k, '=' :: v) => if isName k then (value? v).map fun q => (lower k, q) else none
  | _ => none

/-- The parameters of a list of words. -/
@[expose] def params (ws : List (List Char)) : Except String (List (List Char × ℚ)) :=
  ws.mapM fun w => match param? w with
    | some p => .ok p
    | none => .error ("malformed parameter: " ++ String.ofList w)

/-- Rejects keys outside `allowed` and repeated keys. -/
@[expose] def checkKeys (allowed : List (List Char)) (kv : List (List Char × ℚ)) :
    Except String Unit :=
  match kv.find? (fun p => !allowed.contains p.1) with
  | some p => .error ("unsupported parameter: " ++ String.ofList p.1)
  | none => if (kv.map (·.1)).Nodup then .ok () else .error "repeated parameter"

/-- The value of key `k`, or the default `d`. -/
@[expose] def lookupParam (kv : List (List Char × ℚ)) (k : List Char) (d : ℚ) : ℚ :=
  ((kv.find? (·.1 == k)).map (·.2)).getD d

/-- The parameter words before a closing `)`, which is removed with any word left empty. -/
@[expose] def closeParams (ws : List (List Char)) : Except String (List (List Char)) :=
  match ws.getLast? with
  | some w =>
    if w.getLast? == some ')' then .ok ((ws.dropLast ++ [w.dropLast]).filter (!·.isEmpty))
    else .error "malformed .model: missing `)`"
  | none => .error "malformed .model: missing `)`"

/-- The type word and the parameter words of a `.model` card, without parentheses. -/
@[expose] def modelWords (t : List Char) (ps : List (List Char)) :
    Except String (List Char × List (List Char)) :=
  match t.span (· != '(') with
  | (ty, '(' :: r) => (closeParams (r :: ps)).map fun ws => (ty, ws)
  | _ =>
    match ps with
    | ('(' :: p) :: ps' => (closeParams (p :: ps')).map fun ws => (t, ws)
    | _ => .ok (t, ps)

/-- The model of a type word (lower case) and its parameters. -/
@[expose] def modelKind (ty : List Char) (kv : List (List Char × ℚ)) : Except String ModelKind :=
  if ty = "d".toList then
    (checkKeys ["is".toList, "n".toList] kv).map fun _ =>
      .diode (lookupParam kv "is".toList (1 / 10 ^ 14)) (lookupParam kv "n".toList 1)
  else if ty = "nmos".toList ∨ ty = "pmos".toList then
    match checkKeys ["level".toList, "vto".toList, "kp".toList, "lambda".toList, "is".toList]
      kv with
    | .error e => .error e
    | .ok _ =>
      if lookupParam kv "level".toList 1 ≠ 1 then .error "unsupported MOSFET level" else
      .ok (.mos1 (if ty = "nmos".toList then .nmos else .pmos)
        (lookupParam kv "vto".toList 0) (lookupParam kv "kp".toList (2 / 10 ^ 5))
        (lookupParam kv "lambda".toList 0) (lookupParam kv "is".toList (1 / 10 ^ 14)))
  else .error ("unsupported model type: " ++ String.ofList ty)

/-- A `.model` card, after `.model`. -/
@[expose] def modelCard : List (List Char) → Except String ModelCard
  | name :: t :: ps =>
    if !isName name then .error "malformed model name" else
    match modelWords t ps with
    | .error e => .error e
    | .ok (ty, ws) =>
      match params ws with
      | .error e => .error e
      | .ok kv =>
        match modelKind (lower ty) kv with
        | .error e => .error e
        | .ok k => if k.valid then .ok ⟨name, k⟩ else .error "unsupported model parameter value"
  | _ => .error "malformed .model"

/-- A device line, after its name. -/
@[expose] def deviceCard (name : List Char) (ws : List (List Char)) : Except String DeviceCard :=
  if !isName name then .error "malformed name" else
  let finish := fun (c : DeviceCard) =>
    if c.valid then Except.ok c
    else .error ("unsupported parameter value in " ++ String.ofList name)
  if (name.headD ' ').toLower = 'd' then
    match ws with
    | a :: c :: m :: ps =>
      if !(isNodeName a && isNodeName c && isName m) then .error "malformed diode" else
      match params ps with
      | .error e => .error e
      | .ok kv =>
        match checkKeys ["area".toList, "m".toList] kv with
        | .error e => .error e
        | .ok _ => finish (.diode name a c m (lookupParam kv "area".toList 1)
            (lookupParam kv "m".toList 1))
    | _ => .error "malformed diode"
  else
    match ws with
    | d :: g :: s :: b :: m :: ps =>
      if !(isNodeName d && isNodeName g && isNodeName s && isNodeName b && isName m) then
        .error "malformed MOSFET" else
      match params ps with
      | .error e => .error e
      | .ok kv =>
        match checkKeys ["w".toList, "l".toList, "m".toList] kv with
        | .error e => .error e
        | .ok _ => finish (.mos1 name d g s b m (lookupParam kv "w".toList (1 / 10 ^ 4))
            (lookupParam kv "l".toList (1 / 10 ^ 4)) (lookupParam kv "m".toList 1))
    | _ => .error "malformed MOSFET"

/-- Whether a word starts a model or device line: `.model`, or a name starting with `D` or
`M`. -/
@[expose] def isDevWord (w : List Char) : Bool :=
  lower w == ".model".toList || (w.headD ' ').toLower == 'd' || (w.headD ' ').toLower == 'm'

/-- Whether a line is a model or device line. -/
@[expose] def isDevLine (l : List Char) : Bool :=
  match words l with
  | w :: _ => isDevWord w
  | [] => false

/-- Whether a line starts with the word `w` (in either case). -/
@[expose] def startsWith (w : List Char) (l : List Char) : Bool :=
  (words l).head?.map lower == some w

/-- **Separating the model and device lines** of the lines before `.end`, outside `.subckt`
definitions (`sub` says whether a definition is open), from the other lines. -/
@[expose] def splitDev : Bool → List (List Char) → List (List Char) × List (List Char)
  | _, [] => ([], [])
  | sub, l :: ls =>
    if isEndLine l then ([], l :: ls) else
    let r := splitDev (if startsWith ".subckt".toList l then true
      else if startsWith ".ends".toList l then false else sub) ls
    if !sub && isDevLine l then (l :: r.1, r.2) else (r.1, l :: r.2)

/-- A model card or a device line. -/
@[expose] def devCard (l : List Char) : Except String (ModelCard ⊕ DeviceCard) :=
  match words l with
  | w :: ws =>
    if lower w = ".model".toList then (modelCard ws).map .inl else (deviceCard w ws).map .inr
  | [] => .error "empty line"

/-- The model cards and device lines of a list of lines, in order. -/
@[expose] def devCards : List (List Char) → Except String (List ModelCard × List DeviceCard)
  | [] => .ok ([], [])
  | l :: ls =>
    match devCard l, devCards ls with
    | .ok (.inl m), .ok (ms, ds) => .ok (m :: ms, ds)
    | .ok (.inr d), .ok (ms, ds) => .ok (ms, d :: ds)
    | .error e, _ => .error e
    | _, .error e => .error e

/-! ### Resolving and checking -/

/-- A netlist with devices read from text: its linear part, as `parse` reads it, and its model
cards and device lines. -/
structure ParsedDeviceNetlist where
  /-- The linear netlist of the lines other than model and device lines. -/
  linear : ParsedNetlist
  /-- The model cards, in order. -/
  models : List ModelCard
  /-- The device lines, in order. -/
  devices : List DeviceCard
  deriving @[expose] DecidableEq

/-- The model named `m` (up to case). -/
@[expose] def findModel (ms : List ModelCard) (m : List Char) : Option ModelKind :=
  (ms.find? fun c => lower c.name == lower m).map (·.kind)

/-- Whether a device refers to a model of its kind. -/
@[expose] def DeviceCard.modelOk (ms : List ModelCard) (d : DeviceCard) : Bool :=
  match d, findModel ms d.model with
  | .diode .., some (.diode ..) => true
  | .mos1 .., some (.mos1 ..) => true
  | _, _ => false

/-- **The checks of a netlist with devices**: model names distinct up to case; device names
distinct up to case from each other and from the linear elements' names; no node of a device
that differs only in case from another node; and every device's model present and of its
kind. (The linear netlist's own names are checked by `resolve`.) -/
@[expose] def checkDevices (L : ParsedNetlist) (ms : List ModelCard) (ds : List DeviceCard) :
    Except String Unit :=
  let dn := (ds.flatMap (·.nodes)).filter (· != ['0'])
  if !(ms.map (lower ·.name)).Nodup then .error "duplicate model names" else
  if !((ds.map (lower ·.name)).Nodup &&
    ds.all fun d => !(L.branchNames.map lower).contains (lower d.name)) then
    .error "duplicate element names"
  else if !(dn.all fun n => (L.nodeNames ++ dn).all fun m => lower m != lower n || m == n) then
    .error "node names that differ only in case" else
  match ds.find? (!·.modelOk ms) with
  | some d => .error ("missing or mismatched model for " ++ String.ofList d.name)
  | none => .ok ()

/-- The netlist with devices from a linear reading and the model and device lines. -/
@[expose] def readDevices (L : Except String ParsedNetlist) (dl : List (List Char)) :
    Except String ParsedDeviceNetlist :=
  match L, devCards dl with
  | .error e, _ => .error e
  | _, .error e => .error e
  | .ok L, .ok (ms, ds) =>
    match checkDevices L ms ds with
    | .error e => .error e
    | .ok _ => .ok ⟨L, ms, ds⟩

/-- **The reader of flat netlists with devices.** -/
@[expose] def parseDevices (s : String) : Except String ParsedDeviceNetlist :=
  let p := splitDev false (lines s.toList).tail
  readDevices (match cards p.2 with
    | .ok cs => resolve cs
    | .error e => .error e) p.1

/-- The ground `gnd` in the node positions of a device line is replaced by `0`, as
`Cslib.Electrical.Text.mapGnd` does for the other lines. -/
@[expose] def mapDevGnd (l : List Char) : List Char :=
  match words l with
  | w :: ws =>
    let n := if (w.headD ' ').toLower = 'd' then 2
      else if (w.headD ' ').toLower = 'm' then 4 else 0
    if n ≠ 0 ∧ (ws.take n).any isGnd then
      [' '].intercalate (w :: (ws.take n).map (fun v => if isGnd v then ['0'] else v) ++
        ws.drop n)
    else l
  | [] => l

/-- **The hierarchical reader with devices**, with the files `files` for `.include`. When the top
level contains a subcircuit call, top-level device names and terminal nodes may not contain `.`,
matching `Cslib.Electrical.Text.checkDeck`. -/
@[expose] def parseHierDevices (files : List (List Char × String)) (s : String) :
    Except String ParsedDeviceNetlist :=
  match expandIncludes (files.map (·.1)) files.length files (lines s.toList).tail with
  | .error e => .error e
  | .ok ls =>
    let p := splitDev false ls
    match hcards (p.2.map mapGnd) with
    | .error e => .error e
    | .ok hs =>
      match group none hs with
      | .error e => .error e
      | .ok d =>
        match checkDeck d with
        | .error e => .error e
        | .ok _ =>
          match expand (d.defs.map (lower ·.name)) (d.defs.length + 1) d.defs Env.top d.top with
          | .error e => .error e
          | .ok cs =>
            match readDevices (resolve cs) (p.1.map mapDevGnd) with
            | .error e => .error e
            | .ok P =>
              if d.top.any HItem.isInst &&
                  !(P.devices.all fun c => isDotFree c.name && c.nodes.all isDotFree) then
                .error "`.` in a name of a netlist with subcircuit calls"
              else .ok P

/-- **Hierarchical device dot-hygiene**: whenever `parseHierDevices` succeeds, its parsed
top-level linear deck `d` satisfies that if `d` contains a subcircuit call (`X`), every top-level
device name and terminal node is dot-free (so by `Cslib.Electrical.Text.qualNode_ne_dotFree`, no
top-level device node can capture a qualified internal node `x.m` of a subcircuit instance). -/
theorem devices_dotFree_of_parseHierDevices {files : List (List Char × String)} {s : String}
    {P : ParsedDeviceNetlist} (hP : parseHierDevices files s = .ok P) :
    ∃ ls hs d,
      expandIncludes (files.map (·.1)) files.length files (lines s.toList).tail = .ok ls ∧
      hcards ((splitDev false ls).2.map mapGnd) = .ok hs ∧
      group none hs = .ok d ∧
      (d.top.any HItem.isInst = true →
        ∀ c ∈ P.devices, isDotFree c.name = true ∧ ∀ n ∈ c.nodes, isDotFree n = true) := by
  unfold parseHierDevices at hP
  rcases hinc : expandIncludes (files.map (·.1)) files.length files (lines s.toList).tail with
    e | ls
  · simp [hinc] at hP
  rcases hh : hcards ((splitDev false ls).2.map mapGnd) with e | hs
  · simp [hinc, hh] at hP
  rcases hg : group none hs with e | d
  · simp [hinc, hh, hg] at hP
  refine ⟨ls, hs, d, hinc, hh, hg, fun hinst => ?_⟩
  simp only [hinc, hh, hg] at hP
  rcases hc : checkDeck d with e | u
  · simp [hc] at hP
  rcases hexp : expand (d.defs.map (lower ·.name)) (d.defs.length + 1) d.defs Env.top d.top with
    e | cs
  · simp [hc, hexp] at hP
  rcases hrd : readDevices (resolve cs) ((splitDev false ls).1.map mapDevGnd) with e | Q
  · simp [hc, hexp, hrd] at hP
  simp only [hc, hexp, hrd, hinst, Bool.true_and] at hP
  by_cases hall : Q.devices.all (fun c => isDotFree c.name && c.nodes.all isDotFree) = true
  · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hP
    subst hP
    intro c hcQ
    simpa only [Bool.and_eq_true, List.all_eq_true] using List.all_eq_true.1 hall c hcQ
  · simp [hall] at hP

/-! ### The circuit -/

namespace ParsedDeviceNetlist

variable (P : ParsedDeviceNetlist)

/-- The node names: those of the linear netlist, then the nodes that only devices name, in
order of first appearance. -/
@[expose] def nodeNames : List (List Char) :=
  P.linear.nodeNames ++ ((P.devices.flatMap (·.nodes)).filter fun n =>
    n != ['0'] && !P.linear.nodeNames.contains n).eraseDups

/-- The device of a device line, with the node numbers of `names` and its model's parameters:
`IS · AREA · M` for a diode, `β = KP · M · W / L` and `IS · M` for a MOSFET. -/
@[expose] def toDevice (names : List (List Char)) (ms : List ModelCard) : DeviceCard → Device
  | .diode _ a c m area mult =>
    match findModel ms m with
    | some (.diode is n) => .diode (nodeIndex names a) (nodeIndex names c) (is * area * mult) n
    | _ => default
  | .mos1 _ d g s b m w l mult =>
    match findModel ms m with
    | some (.mos1 pol vto kp lambda is) =>
      .mos1 (nodeIndex names d) (nodeIndex names g) (nodeIndex names s) (nodeIndex names b) pol
        (kp * mult * w / l) lambda vto (is * mult)
    | _ => default

/-- The devices of the netlist. -/
@[expose] def devicesOf : List Device := P.devices.map (toDevice P.nodeNames P.models)

/-- **The circuit described by the text**: the linear netlist over all nodes, and the nonlinear
branches of the devices with ngspice's laws. -/
@[expose] noncomputable def circuit : NonlinearNetlist where
  linear := { P.linear.netlist with nodes := P.nodeNames.length }
  nonlinear := P.devicesOf.flatMap Device.branches

end ParsedDeviceNetlist

/-! ### Kernel witnesses for hierarchical device dot-hygiene -/

private example :
    (match parseHierDevices []
      "t\n.model dm d\n.subckt s a\nR1 a p 100\n.ends\nX1 1 s\nD.X1.D1 1 0 dm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (match parseHierDevices []
      "t\n.model nm nmos\n.subckt s a\nR1 a p 100\n.ends\nX1 1 s\nM.X1.M1 1 2 0 0 nm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (match parseHierDevices []
      "t\n.model dm d\n.subckt s a\nR1 a p 100\n.ends\nX1 1 s\nD1 X1.p 0 dm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (match parseHierDevices []
      "t\n.model dm d\n.subckt s a\nR1 a p 100\n.ends\nX1 1 s\nD1 0 X1.p dm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (match parseHierDevices []
      "t\n.model nm nmos\n.subckt s a\nR1 a p 100\n.ends\nX1 1 s\nM1 X1.p 1 0 0 nm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (match parseHierDevices []
      "t\n.model nm nmos\n.subckt s a\nR1 a p 100\n.ends\nX1 1 s\nM1 1 X1.p 0 0 nm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (match parseHierDevices []
      "t\n.model nm nmos\n.subckt s a\nR1 a p 100\n.ends\nX1 1 s\nM1 1 2 X1.p 0 nm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (match parseHierDevices []
      "t\n.model nm nmos\n.subckt s a\nR1 a p 100\n.ends\nX1 1 s\nM1 1 2 0 X1.p nm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (match parseHierDevices [("inc.lib".toList, "X1 1 s\n")]
      "t\n.model dm d\n.subckt s a\nR1 a p 100\n.ends\n.include inc.lib\nD1 X1.p 0 dm\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

private example :
    (parseHierDevices []
      "t\n.model d.m d\n.model n.m nmos\n.subckt s a b\nR1 a p 100\nR2 p b 100\n.ends\n\
      X1 1 2 s\nD1 2 gnd d.m\nM1 2 1 0 gnd n.m\n.end\n").toBool = true := by
  decide +kernel

private example :
    (parseHierDevices []
      "t\n.model dm d\n.subckt s a\nR1 a p 100\n.ends\nD.1 a.b 0 dm\n.end\n").toBool = true := by
  decide +kernel

/-- Negative witnesses matching subcircuit internal-node capture and dotted device names. -/
private example :
    (match parseHierDevices []
      "title\n.model md d\n.subckt s a\nR1 a mid 1k\nR2 mid 0 1k\n.ends\n\
      X1 in s\nD1 X1.mid 0 md\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true ∧
    (match parseHierDevices []
      "title\n.model md d\n.subckt s a\nR1 a mid 1k\nR2 mid 0 1k\n.ends\n\
      X1 in s\nD1.a in 0 md\n.end\n" with
    | .error e => e == "`.` in a name of a netlist with subcircuit calls"
    | .ok _ => false) = true := by
  decide +kernel

/-- Positive witness: an `X` line inside an uncalled `.subckt` does not trigger top-level
dot rejection on `D.1 a.b 0 dm`. -/
private example :
    (parseHierDevices []
      "t\n.model dm d\n.subckt inner a\nR1 a p 100\n.ends\n\
      .subckt outer a\nX2 a inner\n.ends\nD.1 a.b 0 dm\n.end\n").toBool = true := by
  decide +kernel

end Cslib.Electrical.Text
