namespace SungmaLang

inductive Rewrite where
  | this
  | computed (q : UInt32)
  | factTo (factset computed : UInt32)
  | union (first : Rewrite) (rest : List Rewrite)
  | inter (first : Rewrite) (rest : List Rewrite)
  | excl (base excluded : Rewrite)

namespace Rewrite

mutual
def size : Rewrite → Nat
  | .this | .computed _ | .factTo _ _ => 1
  | .union first rest | .inter first rest => 1 + first.size + sizeEach rest
  | .excl base excluded => 1 + base.size + excluded.size

def sizeEach : List Rewrite → Nat
  | [] => 0
  | t :: ts => t.size + sizeEach ts
end

mutual
def Fits : Rewrite → Prop
  | .this | .computed _ | .factTo _ _ => True
  | .union first rest | .inter first rest =>
      rest.length + 1 ≤ 4294967295 ∧ first.Fits ∧ FitsEach rest
  | .excl base excluded => base.Fits ∧ excluded.Fits

def FitsEach : List Rewrite → Prop
  | [] => True
  | t :: ts => t.Fits ∧ FitsEach ts
end

end Rewrite

mutual
inductive Spells : List UInt32 → Rewrite → Prop where
  | this : Spells [1] .this
  | computed (q : UInt32) : Spells [2, q] (.computed q)
  | factTo (factset q : UInt32) : Spells [3, factset, q] (.factTo factset q)
  | union {count : UInt32} {a b : List UInt32} {first : Rewrite} {rest : List Rewrite} :
      count.toNat = rest.length + 1 → Spells a first → SpellsEach b rest →
      Spells (4 :: count :: (a ++ b)) (.union first rest)
  | inter {count : UInt32} {a b : List UInt32} {first : Rewrite} {rest : List Rewrite} :
      count.toNat = rest.length + 1 → Spells a first → SpellsEach b rest →
      Spells (5 :: count :: (a ++ b)) (.inter first rest)
  | excl {a b : List UInt32} {base excluded : Rewrite} :
      Spells a base → Spells b excluded → Spells (6 :: (a ++ b)) (.excl base excluded)

inductive SpellsEach : List UInt32 → List Rewrite → Prop where
  | nil : SpellsEach [] []
  | cons {a b : List UInt32} {t : Rewrite} {ts : List Rewrite} :
      Spells a t → SpellsEach b ts → SpellsEach (a ++ b) (t :: ts)
end

def WellFormed (b : List UInt32) : Prop := ∃ t, Spells b t

structure Meaning (M : Type) where
  this : M
  computed : UInt32 → M
  factTo : UInt32 → UInt32 → M
  union : M → M → M
  inter : M → M → M
  excl : M → M → M

namespace Meaning

variable {M : Type} (m : Meaning M)

mutual
def of : Rewrite → M
  | .this => m.this
  | .computed q => m.computed q
  | .factTo factset q => m.factTo factset q
  | .union first rest => (ofEach rest).foldl m.union (of first)
  | .inter first rest => (ofEach rest).foldl m.inter (of first)
  | .excl base excluded => m.excl (of base) (of excluded)

def ofEach : List Rewrite → List M
  | [] => []
  | t :: ts => of t :: ofEach ts
end

end Meaning

end SungmaLang
