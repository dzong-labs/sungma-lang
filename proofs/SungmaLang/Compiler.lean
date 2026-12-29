import SungmaLang.Model

namespace SungmaLang

def countWord (n : Nat) : Option UInt32 :=
  if n ≤ 4294967295 then some (UInt32.ofNat n) else none

mutual
def compile : Rewrite → Option (List UInt32)
  | .this => some [1]
  | .computed q => some [2, q]
  | .factTo factset q => some [3, factset, q]
  | .union first rest => do
      let count ← countWord (rest.length + 1)
      let a ← compile first
      let b ← compileEach rest
      some (4 :: count :: (a ++ b))
  | .inter first rest => do
      let count ← countWord (rest.length + 1)
      let a ← compile first
      let b ← compileEach rest
      some (5 :: count :: (a ++ b))
  | .excl base excluded => do
      let a ← compile base
      let b ← compile excluded
      some (6 :: (a ++ b))

def compileEach : List Rewrite → Option (List UInt32)
  | [] => some []
  | t :: ts => do
      let a ← compile t
      let b ← compileEach ts
      some (a ++ b)
end

abbrev Reader (α : Type) := List UInt32 → Option (α × List UInt32)

def readMany {α : Type} (read : Reader α) : Nat → Reader (List α)
  | 0, words => some ([], words)
  | n + 1, words => do
      let (x, words) ← read words
      let (xs, words) ← readMany read n words
      some (x :: xs, words)

def readOperands {α : Type} (read : Reader α) (count : UInt32) : Reader (α × List α) :=
  fun words =>
    if count = 0 then none
    else do
      let (first, words) ← read words
      let (rest, words) ← readMany read (count.toNat - 1) words
      some ((first, rest), words)

def parse : Nat → Reader Rewrite
  | 0, _ => none
  | fuel + 1, words =>
      match words with
      | 1 :: words => some (.this, words)
      | 2 :: q :: words => some (.computed q, words)
      | 3 :: factset :: q :: words => some (.factTo factset q, words)
      | 4 :: count :: words => do
          let ((first, rest), words) ← readOperands (parse fuel) count words
          some (.union first rest, words)
      | 5 :: count :: words => do
          let ((first, rest), words) ← readOperands (parse fuel) count words
          some (.inter first rest, words)
      | 6 :: words => do
          let (base, words) ← parse fuel words
          let (excluded, words) ← parse fuel words
          some (.excl base excluded, words)
      | _ => none

def whole {α : Type} : Option (α × List UInt32) → Option α
  | some (x, []) => some x
  | _ => none

def decode (words : List UInt32) : Option Rewrite := whole (parse words.length words)

namespace Meaning

variable {M : Type} (m : Meaning M)

def read : Nat → Reader M
  | 0, _ => none
  | fuel + 1, words =>
      match words with
      | 1 :: words => some (m.this, words)
      | 2 :: q :: words => some (m.computed q, words)
      | 3 :: factset :: q :: words => some (m.factTo factset q, words)
      | 4 :: count :: words => do
          let ((first, rest), words) ← readOperands (read fuel) count words
          some (rest.foldl m.union first, words)
      | 5 :: count :: words => do
          let ((first, rest), words) ← readOperands (read fuel) count words
          some (rest.foldl m.inter first, words)
      | 6 :: words => do
          let (base, words) ← read fuel words
          let (excluded, words) ← read fuel words
          some (m.excl base excluded, words)
      | _ => none

def ofWords (words : List UInt32) : Option M := whole (m.read words.length words)

end Meaning

def wordBytes (w : UInt32) : List UInt8 :=
  [UInt8.ofNat (w.toNat / 16777216), UInt8.ofNat (w.toNat / 65536),
    UInt8.ofNat (w.toNat / 256), UInt8.ofNat w.toNat]

def wordOf (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat)

def bytes : List UInt32 → List UInt8
  | [] => []
  | w :: ws => wordBytes w ++ bytes ws

def wordsOf : List UInt8 → Option (List UInt32)
  | [] => some []
  | a :: b :: c :: d :: rest => (wordsOf rest).map (wordOf a b c d :: ·)
  | _ => none

end SungmaLang
