import SungmaLang.Compiler

open SungmaLang

namespace Compare

abbrev Parse := Except String

def word (s : String) : Parse UInt32 := do
  let some n := s.toNat? | throw s!"not a number: '{s}'"
  unless n ≤ 4294967295 do throw s!"not 32 bits: '{s}'"
  pure (UInt32.ofNat n)

mutual
partial def tree : List String → Parse (Rewrite × List String)
  | "this" :: rest => pure (.this, rest)
  | "computed" :: q :: rest => do pure (.computed (← word q), rest)
  | "fact-to" :: factset :: q :: rest => do
    pure (.factTo (← word factset) (← word q), rest)
  | "(" :: "union" :: rest => do
    let (first, rest) ← tree rest
    let (others, rest) ← operands rest
    pure (.union first others, rest)
  | "(" :: "intersection" :: rest => do
    let (first, rest) ← tree rest
    let (others, rest) ← operands rest
    pure (.inter first others, rest)
  | "exclusion" :: rest => do
    let (base, rest) ← tree rest
    let (excluded, rest) ← tree rest
    pure (.excl base excluded, rest)
  | rest => throw s!"not a tree: {rest.take 3}"

partial def operands : List String → Parse (List Rewrite × List String)
  | ")" :: rest => pure ([], rest)
  | tokens => do
    let (first, rest) ← tree tokens
    let (others, rest) ← operands rest
    pure (first :: others, rest)
end

def hex (bytes : List UInt8) : String :=
  String.ofList (bytes.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

structure Case where
  rewrite : Rewrite
  words : List UInt32
  layout : String

def parse (line : String) : Parse Case := do
  let [spelled, words, bytes] := line.splitOn "\t" | throw "not three fields"
  let (rewrite, rest) ← tree (spelled.splitOn " ")
  unless rest.isEmpty do throw "tokens left over"
  pure { rewrite, words := ← (words.splitOn " ").mapM word, layout := bytes }

def Case.compare (c : Case) : Parse Unit := do
  let some words := compile c.rewrite | throw "Lean refuses the tree"
  unless words == c.words do throw s!"words: Lean {words.take 40}, Rust {c.words.take 40}"
  let lean := hex (bytes words)
  unless lean == c.layout do
    throw s!"bytes: Lean {lean.take 80}, Rust {c.layout.take 80}"

partial def nodes : Rewrite → List String
  | .this => ["this"]
  | .computed _ => ["computed"]
  | .factTo _ _ => ["fact-to"]
  | .union first [] => "union" :: "union of one" :: nodes first
  | .union first others => "union" :: (first :: others).flatMap nodes
  | .inter first [] => "intersection" :: "intersection of one" :: nodes first
  | .inter first others => "intersection" :: (first :: others).flatMap nodes
  | .excl base excluded => "exclusion" :: (nodes base ++ nodes excluded)

def kinds : List String :=
  ["this", "computed", "fact-to", "union", "intersection", "exclusion", "union of one",
    "intersection of one"]

structure Tally where
  compared : Nat := 0
  counts : List Nat := kinds.map fun _ => 0
  disagreements : Nat := 0
  shortest : Option (String × String) := none

def Tally.add (t : Tally) (line : String) (c : Case) : Tally :=
  let seen := nodes c.rewrite
  let t := { t with
    compared := t.compared + 1
    counts := t.counts.zipWith (fun n kind => if seen.contains kind then n + 1 else n) kinds }
  match c.compare with
  | .ok () => t
  | .error why =>
    let shorter := t.shortest.all fun (other, _) => line.length < other.length
    { t with
      disagreements := t.disagreements + 1
      shortest := if shorter then some (line, why) else t.shortest }

partial def read (file : IO.FS.Handle) (number : Nat) (t : Tally) : IO Tally := do
  let text ← file.getLine
  if text.isEmpty then return t
  let [line, ""] := text.splitOn "\n" | throw (.userError s!"line {number}: cut short")
  match parse line with
  | .error why => throw (.userError s!"line {number}: {why}")
  | .ok c => read file (number + 1) (t.add line c)

def run (path : String) (count : Nat) : IO UInt32 := do
  if count == 0 then throw (.userError "nothing to compare")
  let t ← read (← IO.FS.Handle.mk path .read) 1 {}
  if t.compared != count then
    throw (.userError s!"compared {t.compared} cases, told {count}")
  if let some (line, why) := t.shortest then
    IO.println s!"{t.disagreements} of {t.compared} cases disagree. The shortest:\n{why}\n{line.take 2000}"
    return 1
  IO.println s!"{t.compared} cases agree."
  let mut missing := 0
  for name in kinds, n in t.counts do
    IO.println s!"  {n}  {name}"
    if n * 1000 < count then missing := missing + 1
  if missing != 0 then
    IO.println s!"{missing} kinds of node are in fewer than one case in a thousand"
    return 1
  return 0

end Compare

def main : List String → IO UInt32
  | [path, count] => do
    Compare.run path (← IO.ofExcept ((Compare.word count).map (·.toNat)))
  | _ => do
    IO.eprintln "usage: compare <file> <count>"
    return 2
