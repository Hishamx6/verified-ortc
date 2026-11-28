/-
  Main.lean — `verified-ortc-oracle`
  ==================================
  Compiled native Lean 4 CLI executing the formally verified `VerifiedORTC.ortc` function.

  Input protocol (stdin, line-delimited):
    Line 1: `<default_action_nat>`
    Subsequent non-empty lines: `<prefix_bits_or_-> <action_nat>`
      where `-` denotes the empty `/0` prefix `[]`, and e.g. `010` denotes `[false, true, false]`.

  Output protocol (stdout, line-delimited):
    One line per emitted rule: `<prefix_bits_or_-> <action_nat>`
-/
import VerifiedORTC

open VerifiedORTC

def trimWs (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  String.ofList (cs.reverse.dropWhile Char.isWhitespace).reverse

def parsePrefix (s : String) : Except String Prefix := do
  if s == "-" || s == "" then
    return []
  else
    let mut out : Prefix := []
    for ch in s.toList do
      if ch == '0' then
        out := out ++ [false]
      else if ch == '1' then
        out := out ++ [true]
      else
        throw s!"invalid bit character '{ch}' in prefix '{s}'"
    return out

def formatPrefix (p : Prefix) : String :=
  if p.isEmpty then "-"
  else String.ofList (p.map (fun b => if b then '1' else '0'))

def parseNatField (s : String) : Except String Nat :=
  match (trimWs s).toNat? with
  | some n => .ok n
  | none => .error s!"invalid natural number '{s}'"

def runSelfTest : IO UInt32 := do
  let t1 : Table Nat := [([false], 1), ([true], 1)]
  let c1 := ortc t1 0
  if c1 != [([], 1)] then
    IO.eprintln s!"FAIL self-test 1: got {repr c1}"
    return 1
  let t2 : Table Nat :=
    [([false, false], 1), ([false, true], 2), ([true, false], 1), ([true, true], 1)]
  let c2 := ortc t2 0
  if c2 != [([], 1), ([false, true], 2)] then
    IO.eprintln s!"FAIL self-test 2: got {repr c2}"
    return 1
  IO.println "OK verified-ortc-oracle self-test passed"
  return 0

def main (args : List String) : IO UInt32 := do
  if args.contains "--self-test" then
    return (← runSelfTest)
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let lines := input.splitOn "\n"
    |>.map trimWs
    |>.filter (fun l => !l.isEmpty && !l.startsWith "#")
  match lines with
  | [] =>
    IO.eprintln "error: expected first line with default action Nat"
    return 1
  | defLine :: ruleLines =>
    match parseNatField defLine with
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
    | .ok defaultAct =>
      let mut rules : Table Nat := []
      for line in ruleLines do
        let parts := line.splitOn " " |>.filter (fun s => !s.isEmpty)
        match parts with
        | [pStr, aStr] =>
          match parsePrefix pStr, parseNatField aStr with
          | .ok pfx, .ok act =>
            rules := rules ++ [(pfx, act)]
          | .error e, _ =>
            IO.eprintln s!"error: {e}"
            return 1
          | _, .error e =>
            IO.eprintln s!"error: {e}"
            return 1
        | _ =>
          IO.eprintln s!"error: malformed rule line '{line}'"
          return 1
      let compressed := ortc rules defaultAct
      for (pfx, act) in compressed do
        IO.println s!"{formatPrefix pfx} {act}"
      return 0
