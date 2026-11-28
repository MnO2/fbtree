import FbTree

/-!
# Executable model

Reads a trace of operations on standard input and prints one line of output per
operation. `tests/conformance.rs` feeds the same trace to the Rust crate and
requires identical output, including the exact shape of the tree.

The functions run here (`Model.insert`, `Model.delete`, `Model.member`,
`Model.rank`, `Model.get?`) are the very definitions that `FbTree.Theorems`
proves correct, instantiated at byte-string keys.

```
B <n>        select the fanout (first line)
i <hex>      insert            -> 1 if new, 0 if already present
d <hex>      delete            -> 1 if removed, 0 if absent
g <hex>      member            -> 1 / 0
r <hex>      rank              -> number of keys strictly below
s <n>        select            -> =<hex> or -
pf / pl      pop first / last  -> =<hex> or -
shape        print the tree    -> e.g. ([01,02][03])
S <p> <q> x<probe> x<k1>,x<k2>,...
             run the feature search (`FbTree.search`) on a node with the given
             keys and `prefix_len = p`, with hint `q`
                               -> idx eq prefixOk feat hint1,hint2,...
```
-/

open FbTree

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

def parseHex (s : String) : Bytes :=
  let rec go : List Char → Bytes
    | a :: b :: rest => UInt8.ofNat (hexDigit a * 16 + hexDigit b) :: go rest
    | _ => []
  go s.toList

def toHex (k : Bytes) : String :=
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (n + 48) else Char.ofNat (n + 87)
  String.ofList (k.flatMap fun b => [d (b.toNat / 16), d (b.toNat % 16)])

def shape : (h : Nat) → Tree Bytes h → String
  | 0, t => "[" ++ ",".intercalate ((t : List Bytes).map toHex) ++ "]"
  | h + 1, t => "(" ++ String.join ((t : List (Slot Bytes (Tree Bytes h))).map fun s => shape h s.child) ++ ")"

def showOpt : Option Bytes → String
  | some k => "=" ++ toHex k
  | none => "-"

def bit (b : Bool) : String := if b then "1" else "0"

/-- Runs the model of the node search and of `child_hint` for every key. -/
def searchLine (args : List String) : String :=
  match args with
  | [p, q, probe, keys] =>
    let p := p.toNat!
    let q := q.toNat!
    let key := parseHex (probe.drop 1).toString
    let ks : List Bytes :=
      if keys == "-" then [] else (keys.splitOn ",").map fun k => parseHex (k.drop 1).toString
    let lanes := ks.map (fun k => feature k p) ++ List.replicate (64 - ks.length) PAD
    let r := search ks p lanes key q
    let hints := ks.map fun a => toString (childHint p r.prefixOk key a q)
    s!"{r.idx} {bit r.eq} {bit r.prefixOk} {r.feat} {",".intercalate hints}"
  | _ => "?"

partial def loop (inp out : IO.FS.Stream) (P : Params) (m : Model Bytes) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let line := (line.dropEndWhile fun c => c == '\n' || c == '\r').toString
  let arg := (line.drop 2).toString
  if line.startsWith "B " then
    loop inp out (Params.ofFanout arg.toNat!) m
  else if line.startsWith "i " then
    let k := parseHex arg
    out.putStrLn (bit !(m.member k))
    loop inp out P (m.insert P k)
  else if line.startsWith "d " then
    let k := parseHex arg
    out.putStrLn (bit (m.member k))
    loop inp out P (m.delete P k)
  else if line.startsWith "g " then
    out.putStrLn (bit (m.member (parseHex arg)))
    loop inp out P m
  else if line.startsWith "r " then
    out.putStrLn (toString (m.rank (parseHex arg)))
    loop inp out P m
  else if line.startsWith "s " then
    out.putStrLn (showOpt (m.get? arg.toNat!))
    loop inp out P m
  else if line == "pf" || line == "pl" then
    let n := m.toList.length
    let k := if line == "pf" then m.get? 0 else m.get? (n - 1)
    out.putStrLn (showOpt k)
    match k with
    | some k => loop inp out P (m.delete P k)
    | none => loop inp out P m
  else if line.startsWith "S " then
    out.putStrLn (searchLine (arg.splitOn " "))
    loop inp out P m
  else if line == "shape" then
    out.putStrLn (shape m.height m.root)
    loop inp out P m
  else
    loop inp out P m

def main : IO Unit := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  loop inp out (Params.ofFanout 60) Model.empty
