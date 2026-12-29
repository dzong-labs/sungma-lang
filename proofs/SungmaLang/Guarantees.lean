import SungmaLang.Machine

namespace SungmaLang.Guarantees

theorem cg1 (t : Rewrite) (b : List UInt32) (h : compile t = some b) : decode b = some t :=
  (decode_iff_spells b t).2 (compile_spells t b h)

theorem cg1_decoder (b : List UInt32) (t : Rewrite) : decode b = some t ↔ Spells b t :=
  decode_iff_spells b t

theorem cg1_compiler (t : Rewrite) (b : List UInt32) : compile t = some b ↔ Spells b t :=
  ⟨compile_spells t b, spells_compile t b⟩

theorem cg1_one_reading (b : List UInt32) (t u : Rewrite) (ht : Spells b t) (hu : Spells b u) :
    t = u :=
  Option.some.inj
    (((decode_iff_spells b t).2 ht).symm.trans ((decode_iff_spells b u).2 hu))

theorem cg1_no_proper_prefix (a b : List UInt32) (t u : Rewrite) (ha : Spells a t)
    (hb : Spells b u) (pre : a <+: b) : a = b := by
  obtain ⟨tail, rfl⟩ := pre
  have h₁ := parse_spells t a ha (a ++ tail).length (by simp) tail
  have h₂ := parse_spells u (a ++ tail) hb (a ++ tail).length (Nat.le_refl _) []
  rw [List.append_nil, h₁] at h₂
  simp only [Option.some.injEq, Prod.mk.injEq] at h₂
  rw [h₂.2, List.append_nil]

theorem cg2 {M : Type} (m : Meaning M) (t : Rewrite) (b : List UInt32) (h : compile t = some b) :
    m.ofWords b = some (m.of t) := by
  rw [ofWords_eq_decode, cg1 t b h]
  rfl

theorem cg2_any_list {M : Type} (m : Meaning M) (b : List UInt32) :
    m.ofWords b = (decode b).map m.of :=
  ofWords_eq_decode m b

theorem cg3 (t : Rewrite) (b : List UInt32) (h : compile t = some b) : WellFormed b :=
  ⟨t, compile_spells t b h⟩

theorem cg4 (t : Rewrite) : compile t = none ↔ ¬ t.Fits := by
  rw [← compiles_iff_fits]
  cases compile t <;> simp

theorem cg4_list (t : Rewrite) : (∃ b, compile t = some b) ↔ t.Fits :=
  compiles_iff_fits t

theorem cg5 (b : List UInt32) : wordsOf (bytes b) = some b ∧ (bytes b).length = 4 * b.length :=
  ⟨wordsOf_bytes b, bytes_length b⟩

theorem cg5_order (w : UInt32) (b : List UInt32) :
    bytes (w :: b) =
      UInt8.ofNat (w.toNat / 16777216) :: UInt8.ofNat (w.toNat / 65536) ::
        UInt8.ofNat (w.toNat / 256) :: UInt8.ofNat w.toNat :: bytes b :=
  rfl

theorem cg5_only (x : List UInt8) (b : List UInt32) (h : wordsOf x = some b) : bytes b = x :=
  bytes_wordsOf x b h

theorem cg5_ragged (x : List UInt8) (h : x.length % 4 ≠ 0) : wordsOf x = none := by
  cases hb : wordsOf x with
  | none => rfl
  | some b =>
    rw [← bytes_wordsOf x b hb, bytes_length] at h
    omega

theorem cg7_length (t : Rewrite) (b : List UInt32) (h : compile t = some b) :
    b.length ≤ 3 * t.size :=
  spells_length t b (compile_spells t b h)

theorem cg7_steps (t : Rewrite) : run (2 * t.size) (start t) = some (compile t) :=
  run_start t

theorem cg7_space (t : Rewrite) (n : Nat) (s : State) (h : after n (start t) = some s) :
    s.stack.length ≤ t.size ∧ s.out.length ≤ 3 * t.size := by
  have bound := after_shrinks n (start t) s h
  have := length_le_weight s.stack
  simp [start, total, Item.weight, Item.nodes] at bound
  omega

end SungmaLang.Guarantees
