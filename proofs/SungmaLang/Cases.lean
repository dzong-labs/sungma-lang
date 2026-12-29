import SungmaLang.Machine

namespace SungmaLang.Cases

open Rewrite

def parent : UInt32 := 3
def viewer : UInt32 := 4
def editor : UInt32 := 5
def banned : UInt32 := 9

def both (a b : Rewrite) : Rewrite := .union a [b]

def Compiles (t : Rewrite) (b : List UInt32) : Prop := compile t = some b ∧ decode b = some t

example : Compiles .this [1] := ⟨rfl, rfl⟩
example : bytes [1] = [0, 0, 0, 1] := rfl

example : Compiles (both .this (.computed editor)) [4, 2, 1, 2, 5] := ⟨rfl, rfl⟩
example : bytes [4, 2, 1, 2, 5] =
    [0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 5] := rfl

example : Compiles (.excl (both .this (.computed editor)) (.computed banned))
    [6, 4, 2, 1, 2, 5, 2, 9] := ⟨rfl, rfl⟩
example : bytes [6, 4, 2, 1, 2, 5, 2, 9] =
    [0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 1,
      0, 0, 0, 2, 0, 0, 0, 5, 0, 0, 0, 2, 0, 0, 0, 9] := rfl

example : Compiles (both .this (.factTo parent viewer)) [4, 2, 1, 3, 3, 4] := ⟨rfl, rfl⟩
example : bytes [4, 2, 1, 3, 3, 4] =
    [0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 4] := rfl

example : decode [] = none := rfl
example : decode [7] = none := rfl
example : decode [4, 0] = none := rfl
example : decode [4, 3, 1, 2, 5] = none := rfl
example : decode [1, 2, 5] = none := rfl

example : Compiles (both (.computed editor) (both (.computed banned) (.computed viewer)))
    [4, 2, 2, 5, 4, 2, 2, 9, 2, 4] := ⟨rfl, rfl⟩
example : Compiles (.union (.computed editor) [.computed banned, .computed viewer])
    [4, 3, 2, 5, 2, 9, 2, 4] := ⟨rfl, rfl⟩

example : Compiles (.excl (.computed editor) (.computed banned)) [6, 2, 5, 2, 9] := ⟨rfl, rfl⟩
example : Compiles (.excl (.computed banned) (.computed editor)) [6, 2, 9, 2, 5] := ⟨rfl, rfl⟩

def holds (ids : List UInt32) : Meaning Bool :=
  ⟨false, fun q => ids.contains q, fun _ _ => false, (· || ·), (· && ·), fun a b => a && !b⟩

example : (holds [editor]).ofWords [6, 2, 5, 2, 9] = some true := rfl
example : (holds [editor]).ofWords [6, 2, 9, 2, 5] = some false := rfl
example : (holds [banned]).ofWords [6, 2, 9, 2, 5] = some true := rfl
example : (holds [editor, banned]).ofWords [6, 2, 9, 2, 5] = some false := rfl

example : Compiles (.excl (.excl (.computed editor) (.computed banned)) (.computed viewer))
    [6, 6, 2, 5, 2, 9, 2, 4] := ⟨rfl, rfl⟩
example : Compiles (.excl (.computed editor) (.excl (.computed banned) (.computed viewer)))
    [6, 2, 5, 6, 2, 9, 2, 4] := ⟨rfl, rfl⟩
example : (holds [editor, banned, viewer]).ofWords [6, 6, 2, 5, 2, 9, 2, 4] = some false := rfl
example : (holds [editor, banned, viewer]).ofWords [6, 2, 5, 6, 2, 9, 2, 4] = some true := rfl

example : Compiles (.union (.computed editor) []) [4, 1, 2, 5] := ⟨rfl, rfl⟩

example : Compiles (.computed viewer) [2, 4] := ⟨rfl, rfl⟩

example : Compiles (.computed 0) [2, 0] := ⟨rfl, rfl⟩
example : Compiles (.computed 4294967295) [2, 4294967295] := ⟨rfl, rfl⟩
example : Compiles (.computed 16909060) [2, 16909060] := ⟨rfl, rfl⟩
example : bytes [16909060] = [1, 2, 3, 4] := rfl
example : bytes [0, 4294967295] = [0, 0, 0, 0, 255, 255, 255, 255] := rfl
example : wordsOf [0, 0, 0, 0, 255, 255, 255, 255] = some [0, 4294967295] := rfl
example : wordsOf [0, 0, 1] = none := rfl

example : countWord 4294967295 = some 4294967295 := rfl
example : countWord 4294967296 = none := rfl

example : Compiles (both (.computed editor) (.computed editor)) [4, 2, 2, 5, 2, 5] := ⟨rfl, rfl⟩

example : Compiles (.excl (.computed 5) (.computed 5)) [6, 2, 5, 2, 5] := ⟨rfl, rfl⟩

example : Compiles (.inter (.computed editor) [.computed viewer]) [5, 2, 2, 5, 2, 4] := ⟨rfl, rfl⟩

example : run 2 (start .this) = some (some [1]) := rfl
example : run 8 (start (.excl (.computed editor) (.computed banned))) =
    some (some [6, 2, 5, 2, 9]) := rfl

end SungmaLang.Cases
