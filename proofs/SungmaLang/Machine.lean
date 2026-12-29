import SungmaLang.Lemmas

namespace SungmaLang

open Rewrite

inductive Item where
  | node (t : Rewrite)
  | operands (ts : List Rewrite)

structure State where
  stack : List Item
  out : List UInt32

inductive Step where
  | next (s : State)
  | stop (result : Option (List UInt32))

def openOperands (opcode : UInt32) (first : Rewrite) (rest : List Rewrite)
    (stack : List Item) (out : List UInt32) : Step :=
  match countWord (rest.length + 1) with
  | none => .stop none
  | some count => .next ⟨.node first :: .operands rest :: stack, out ++ [opcode, count]⟩

def step : State → Step
  | ⟨[], out⟩ => .stop (some out)
  | ⟨.operands [] :: stack, out⟩ => .next ⟨stack, out⟩
  | ⟨.operands (t :: ts) :: stack, out⟩ => .next ⟨.node t :: .operands ts :: stack, out⟩
  | ⟨.node .this :: stack, out⟩ => .next ⟨stack, out ++ [1]⟩
  | ⟨.node (.computed q) :: stack, out⟩ => .next ⟨stack, out ++ [2, q]⟩
  | ⟨.node (.factTo factset q) :: stack, out⟩ => .next ⟨stack, out ++ [3, factset, q]⟩
  | ⟨.node (.union first rest) :: stack, out⟩ => openOperands 4 first rest stack out
  | ⟨.node (.inter first rest) :: stack, out⟩ => openOperands 5 first rest stack out
  | ⟨.node (.excl base excluded) :: stack, out⟩ =>
      .next ⟨.node base :: .node excluded :: stack, out ++ [6]⟩

def run : Nat → State → Option (Option (List UInt32))
  | 0, _ => none
  | n + 1, s =>
      match step s with
      | .next s => run n s
      | .stop result => some result

def after : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
      match step s with
      | .next s => after n s
      | .stop _ => none

def start (t : Rewrite) : State := ⟨[.node t], []⟩

def Runs (s : State) (bound : Nat) (result : Option (List UInt32))
    (then_ : List UInt32 → State) : Prop :=
  ∃ j, j ≤ bound ∧ ∀ n, run (j + n) s =
    match result with
    | none => some none
    | some b => run n (then_ b)

theorem run_next {s s' : State} (h : step s = .next s') (n : Nat) : run (n + 1) s = run n s' := by
  simp [run, h]

theorem Runs.next {s s' : State} {bound bound' : Nat} {r : Option (List UInt32)}
    {k : List UInt32 → State} (h : step s = .next s') (rest : Runs s' bound r k)
    (le : bound + 1 ≤ bound') : Runs s bound' r k := by
  obtain ⟨j, hj, hr⟩ := rest
  refine ⟨j + 1, by omega, fun n => ?_⟩
  rw [Nat.add_right_comm, run_next h]
  exact hr n

theorem Runs.refused {s : State} {bound : Nat} {k : List UInt32 → State}
    (h : step s = .stop none) (le : 1 ≤ bound) : Runs s bound none k :=
  ⟨1, le, fun n => by simp [Nat.add_comm, run, h]⟩

theorem Runs.seq {s : State} {b₁ b₂ bound : Nat} {r₁ r₂ : Option (List UInt32)}
    {k₁ k₂ : List UInt32 → State} (first : Runs s b₁ r₁ k₁)
    (second : ∀ a, r₁ = some a → Runs (k₁ a) b₂ r₂ (fun b => k₂ (a ++ b)))
    (le : b₁ + b₂ ≤ bound) :
    Runs s bound (r₁.bind fun a => r₂.bind fun b => some (a ++ b)) k₂ := by
  obtain ⟨i, hi, hfirst⟩ := first
  cases r₁ with
  | none => exact ⟨i, by omega, fun n => hfirst n⟩
  | some a =>
    obtain ⟨j, hj, hsecond⟩ := second a rfl
    refine ⟨i + j, by omega, fun n => ?_⟩
    rw [Nat.add_assoc, hfirst]
    cases r₂ <;> exact hsecond n

theorem Runs.emit {s : State} {words : List UInt32} {stack : List Item} {out : List UInt32}
    {bound : Nat} (h : step s = .next ⟨stack, out ++ words⟩) (le : 1 ≤ bound) :
    Runs s bound (some words) (fun b => ⟨stack, out ++ b⟩) :=
  ⟨1, le, fun n => by rw [Nat.add_comm, run_next h]⟩

theorem runs_operator {opcode : UInt32} {first : Rewrite} {rest : List Rewrite} {s : State}
    {stack : List Item} {out : List UInt32} (h : step s = openOperands opcode first rest stack out)
    (runsFirst : ∀ stack out,
      Runs ⟨.node first :: stack, out⟩ (2 * first.size - 1) (compile first) (⟨stack, out ++ ·⟩))
    (runsRest : ∀ out,
      Runs ⟨.operands rest :: stack, out⟩ (2 * sizeEach rest + 1) (compileEach rest)
        (⟨stack, out ++ ·⟩)) :
    Runs s (2 * (1 + first.size + sizeEach rest) - 1)
      (do
        let count ← countWord (rest.length + 1)
        let a ← compile first
        let b ← compileEach rest
        some (opcode :: count :: (a ++ b)))
      (⟨stack, out ++ ·⟩) := by
  have pos := size_pos first
  cases hc : countWord (rest.length + 1) with
  | none => exact .refused (by simp [h, openOperands, hc]) (by omega)
  | some count =>
    have both := Runs.seq (k₂ := fun b => ⟨stack, out ++ [opcode, count] ++ b⟩)
      (runsFirst (.operands rest :: stack) (out ++ [opcode, count]))
      (fun a _ => by
        simpa only [← List.append_assoc] using runsRest (out ++ [opcode, count] ++ a))
      (Nat.le_refl _)
    have whole := Runs.next (s := s) (bound' := 2 * (1 + first.size + sizeEach rest) - 1)
      (by simp [h, openOperands, hc]) both (by omega)
    cases ha : compile first <;> cases hb : compileEach rest <;>
      simpa [Runs, ha, hb] using whole

mutual
theorem runs_node (t : Rewrite) (stack : List Item) (out : List UInt32) :
    Runs ⟨.node t :: stack, out⟩ (2 * t.size - 1) (compile t) (fun b => ⟨stack, out ++ b⟩) := by
  cases t with
  | this | computed q | factTo factset q => exact .emit rfl (by simp [size])
  | union first rest | inter first rest =>
    simp only [size, compile]
    exact runs_operator rfl (runs_node first) (runs_operands rest stack)
  | excl base excluded =>
    have pos := size_pos base
    have pos' := size_pos excluded
    have both := Runs.seq (k₂ := fun b => ⟨stack, out ++ [6] ++ b⟩)
      (runs_node base (.node excluded :: stack) (out ++ [6]))
      (fun a _ => by
        simpa only [← List.append_assoc] using runs_node excluded stack (out ++ [6] ++ a))
      (Nat.le_refl _)
    have whole := Runs.next (s := ⟨.node (.excl base excluded) :: stack, out⟩)
      (bound' := 2 * (Rewrite.excl base excluded).size - 1)
      rfl both (by simp [size]; omega)
    simp only [compile, bind]
    cases ha : compile base <;> cases hb : compile excluded <;>
      simpa [Runs, ha, hb] using whole

theorem runs_operands (ts : List Rewrite) (stack : List Item) (out : List UInt32) :
    Runs ⟨.operands ts :: stack, out⟩ (2 * sizeEach ts + 1) (compileEach ts)
      (fun b => ⟨stack, out ++ b⟩) := by
  cases ts with
  | nil => exact .emit (by simp [step]) (by omega)
  | cons t ts =>
    have pos := size_pos t
    have both := Runs.seq (k₂ := fun b => ⟨stack, out ++ b⟩)
      (runs_node t (.operands ts :: stack) out)
      (fun a _ => by
        simpa only [← List.append_assoc] using runs_operands ts stack (out ++ a))
      (Nat.le_refl _)
    exact .next (s := ⟨.operands (t :: ts) :: stack, out⟩) rfl both (by simp [sizeEach]; omega)
end

theorem run_start (t : Rewrite) : run (2 * t.size) (start t) = some (compile t) := by
  obtain ⟨j, hj, h⟩ := runs_node t [] []
  have pos := size_pos t
  have e : 2 * t.size = j + (2 * t.size - j - 1 + 1) := by omega
  rw [start, e, h]
  cases compile t with
  | none => rfl
  | some b => simp [run, step]

def Item.weight : Item → Nat
  | .node t => t.size
  | .operands ts => 1 + sizeEach ts

def Item.nodes : Item → Nat
  | .node t => t.size
  | .operands ts => sizeEach ts

def total (f : Item → Nat) : List Item → Nat
  | [] => 0
  | i :: stack => f i + total f stack

theorem length_le_weight (stack : List Item) : stack.length ≤ total Item.weight stack := by
  induction stack with
  | nil => simp [total]
  | cons i stack ih =>
    have : 0 < i.weight := by
      cases i with
      | node t => exact size_pos t
      | operands ts => simp [Item.weight]; omega
    simp [total]
    omega

theorem step_shrinks {s s' : State} (h : step s = .next s') :
    total Item.weight s'.stack ≤ total Item.weight s.stack ∧
      s'.out.length + 3 * total Item.nodes s'.stack ≤
        s.out.length + 3 * total Item.nodes s.stack := by
  unfold step at h
  split at h <;> try unfold openOperands at h
  all_goals try split at h
  all_goals cases h
  all_goals simp [total, Item.weight, Item.nodes, size, sizeEach]
  all_goals omega

theorem after_shrinks (n : Nat) (s s' : State) (h : after n s = some s') :
    total Item.weight s'.stack ≤ total Item.weight s.stack ∧
      s'.out.length + 3 * total Item.nodes s'.stack ≤
        s.out.length + 3 * total Item.nodes s.stack := by
  induction n generalizing s with
  | zero => cases h; omega
  | succ n ih =>
    unfold after at h
    split at h
    next s₁ h₁ =>
      have a := step_shrinks h₁
      have b := ih s₁ h
      omega
    · cases h

end SungmaLang
