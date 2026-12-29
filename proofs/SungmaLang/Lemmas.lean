import SungmaLang.Compiler

namespace SungmaLang

open Rewrite

theorem countWord_eq_some {n : Nat} {count : UInt32} (h : countWord n = some count) :
    count.toNat = n := by
  unfold countWord at h
  split at h <;> cases h
  rw [UInt32.toNat_ofNat']
  omega

theorem countWord_toNat (count : UInt32) : countWord count.toNat = some count := by
  have := count.toNat_lt
  unfold countWord
  split
  · rw [UInt32.ofNat_toNat]
  · omega

mutual
theorem compile_spells (t : Rewrite) (b : List UInt32) (h : compile t = some b) : Spells b t := by
  cases t with
  | this => cases h; exact .this
  | computed q => cases h; exact .computed q
  | factTo factset q => cases h; exact .factTo factset q
  | union first rest =>
    simp only [compile, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨count, hc, a, ha, b', hb, rfl⟩ := h
    exact .union (countWord_eq_some hc) (compile_spells first a ha) (compileEach_spells rest b' hb)
  | inter first rest =>
    simp only [compile, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨count, hc, a, ha, b', hb, rfl⟩ := h
    exact .inter (countWord_eq_some hc) (compile_spells first a ha) (compileEach_spells rest b' hb)
  | excl base excluded =>
    simp only [compile, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b', hb, rfl⟩ := h
    exact .excl (compile_spells base a ha) (compile_spells excluded b' hb)

theorem compileEach_spells (ts : List Rewrite) (b : List UInt32) (h : compileEach ts = some b) :
    SpellsEach b ts := by
  cases ts with
  | nil => cases h; exact .nil
  | cons t ts =>
    simp only [compileEach, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b', hb, rfl⟩ := h
    exact .cons (compile_spells t a ha) (compileEach_spells ts b' hb)
end

mutual
theorem spells_compile (t : Rewrite) (b : List UInt32) (h : Spells b t) : compile t = some b := by
  cases h with
  | this => rfl
  | computed q => rfl
  | factTo factset q => rfl
  | @union count a b first rest hc ha hb | @inter count a b first rest hc ha hb =>
    simp [compile, ← hc, countWord_toNat, spells_compile first a ha, spellsEach_compile rest b hb]
  | @excl a b base excluded ha hb =>
    simp [compile, spells_compile base a ha, spells_compile excluded b hb]

theorem spellsEach_compile (ts : List Rewrite) (b : List UInt32) (h : SpellsEach b ts) :
    compileEach ts = some b := by
  cases h with
  | nil => rfl
  | @cons a b t ts ha hb =>
    simp [compileEach, spells_compile t a ha, spellsEach_compile ts b hb]
end

theorem operands_ne_zero {count : UInt32} {n : Nat} (h : count.toNat = n + 1) : count ≠ 0 := by
  intro hz
  subst hz
  simp at h

mutual
theorem parse_spells (t : Rewrite) (b : List UInt32) (h : Spells b t) (fuel : Nat)
    (enough : b.length ≤ fuel) (tail : List UInt32) : parse fuel (b ++ tail) = some (t, tail) := by
  obtain _ | fuel := fuel
  · cases h <;> simp at enough
  cases h with
  | this | computed q | factTo factset q => rfl
  | @union count a b first rest hc ha hb | @inter count a b first rest hc ha hb =>
    simp at enough
    have h₁ := parse_spells first a ha fuel (by omega) (b ++ tail)
    have h₂ := readMany_spells rest b hb fuel (by omega) tail
    simp [parse, readOperands, operands_ne_zero hc, hc, h₁, h₂]
  | @excl a b base excluded ha hb =>
    simp at enough
    have h₁ := parse_spells base a ha fuel (by omega) (b ++ tail)
    have h₂ := parse_spells excluded b hb fuel (by omega) tail
    simp [parse, h₁, h₂]

theorem readMany_spells (ts : List Rewrite) (b : List UInt32) (h : SpellsEach b ts) (fuel : Nat)
    (enough : b.length ≤ fuel) (tail : List UInt32) :
    readMany (parse fuel) ts.length (b ++ tail) = some (ts, tail) := by
  cases h with
  | nil => rfl
  | @cons a b t ts ha hb =>
    simp at enough
    have h₁ := parse_spells t a ha fuel (by omega) (b ++ tail)
    have h₂ := readMany_spells ts b hb fuel (by omega) tail
    simp [readMany, h₁, h₂]
end

def Sound (read : Reader Rewrite) : Prop :=
  ∀ words t tail, read words = some (t, tail) → ∃ b, words = b ++ tail ∧ Spells b t

theorem readMany_sound {read : Reader Rewrite} (sound : Sound read) :
    ∀ n words ts tail, readMany read n words = some (ts, tail) →
      ts.length = n ∧ ∃ b, words = b ++ tail ∧ SpellsEach b ts := by
  intro n
  induction n with
  | zero =>
    intro words ts tail h
    cases h
    exact ⟨rfl, [], rfl, .nil⟩
  | succ n ih =>
    intro words ts tail h
    simp only [readMany, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists,
      Prod.mk.injEq] at h
    obtain ⟨t, w, ht, ts', w', hts, rfl, rfl⟩ := h
    obtain ⟨a, rfl, ha⟩ := sound _ _ _ ht
    obtain ⟨hl, b, rfl, hb⟩ := ih _ _ _ hts
    exact ⟨by simp [hl], a ++ b, by simp, .cons ha hb⟩

theorem readOperands_sound {read : Reader Rewrite} (sound : Sound read) {count : UInt32}
    {words tail : List UInt32} {first : Rewrite} {rest : List Rewrite}
    (h : readOperands read count words = some ((first, rest), tail)) :
    count.toNat = rest.length + 1 ∧
      ∃ a b, words = a ++ b ++ tail ∧ Spells a first ∧ SpellsEach b rest := by
  unfold readOperands at h
  split at h
  · cases h
  next nonzero =>
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨t, w, ht, ts, w', hts, ⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨a, rfl, ha⟩ := sound _ _ _ ht
    obtain ⟨hl, b, rfl, hb⟩ := readMany_sound sound _ _ _ _ hts
    have : count.toNat ≠ 0 := fun hz => nonzero (UInt32.toNat.inj hz)
    exact ⟨by omega, a, b, by simp, ha, hb⟩

theorem parse_sound : ∀ fuel, Sound (parse fuel) := by
  intro fuel
  induction fuel with
  | zero => intro words t tail h; cases h
  | succ fuel ih =>
    intro words t tail h
    unfold parse at h
    split at h
    · cases h; exact ⟨[1], rfl, .this⟩
    · cases h; exact ⟨[2, _], rfl, .computed _⟩
    · cases h; exact ⟨[3, _, _], rfl, .factTo _ _⟩
    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨first, rest, w, hr, rfl, rfl⟩ := h
      obtain ⟨hc, a, b, rfl, ha, hb⟩ := readOperands_sound ih hr
      exact ⟨4 :: _ :: (a ++ b), by simp, .union hc ha hb⟩
    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨first, rest, w, hr, rfl, rfl⟩ := h
      obtain ⟨hc, a, b, rfl, ha, hb⟩ := readOperands_sound ih hr
      exact ⟨5 :: _ :: (a ++ b), by simp, .inter hc ha hb⟩
    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨base, w, hbase, excluded, w', hexcluded, rfl, rfl⟩ := h
      obtain ⟨a, rfl, ha⟩ := ih _ _ _ hbase
      obtain ⟨b, rfl, hb⟩ := ih _ _ _ hexcluded
      exact ⟨6 :: (a ++ b), by simp, .excl ha hb⟩
    · cases h

theorem whole_eq_some {α : Type} {r : Option (α × List UInt32)} {x : α} :
    whole r = some x ↔ r = some (x, []) := by
  unfold whole
  split
  · simp
  next h =>
    constructor
    · intro k; cases k
    · intro k; exact (h x k).elim

theorem decode_iff_spells (b : List UInt32) (t : Rewrite) : decode b = some t ↔ Spells b t := by
  unfold decode
  rw [whole_eq_some]
  constructor
  · intro h
    obtain ⟨a, e, ha⟩ := parse_sound _ _ _ _ h
    rw [List.append_nil] at e
    exact e ▸ ha
  · intro h
    simpa using parse_spells t b h b.length (Nat.le_refl _) []

section

variable {M : Type} (m : Meaning M)

def liftRead (r : Option (Rewrite × List UInt32)) : Option (M × List UInt32) :=
  r.map fun p => (m.of p.1, p.2)

theorem readMany_lift {read : Reader Rewrite} {readM : Reader M}
    (same : ∀ words, readM words = liftRead m (read words)) (n : Nat) (words : List UInt32) :
    readMany readM n words =
      (readMany read n words).map fun p => (Meaning.ofEach m p.1, p.2) := by
  induction n generalizing words with
  | zero => rfl
  | succ n ih =>
    simp only [readMany, same, liftRead]
    cases read words with
    | none => rfl
    | some p =>
      simp only [Option.map_some, bind, Option.bind_some, ih]
      cases readMany read n p.2 <;> rfl

theorem readOperands_lift {read : Reader Rewrite} {readM : Reader M}
    (same : ∀ words, readM words = liftRead m (read words)) (count : UInt32)
    (words : List UInt32) :
    readOperands readM count words =
      (readOperands read count words).map fun p =>
        ((m.of p.1.1, Meaning.ofEach m p.1.2), p.2) := by
  unfold readOperands
  split
  · rfl
  · simp only [same, liftRead]
    cases read words with
    | none => rfl
    | some p =>
      simp only [Option.map_some, bind, Option.bind_some, readMany_lift m same]
      cases readMany read (count.toNat - 1) p.2 <;> rfl

theorem read_eq_parse (fuel : Nat) (words : List UInt32) :
    m.read fuel words = liftRead m (parse fuel words) := by
  induction fuel generalizing words with
  | zero => rfl
  | succ fuel ih =>
    unfold Meaning.read parse
    split
    · rfl
    · rfl
    · rfl
    · simp only [readOperands_lift m ih]
      cases readOperands (parse fuel) _ _ <;> rfl
    · simp only [readOperands_lift m ih]
      cases readOperands (parse fuel) _ _ <;> rfl
    next rest =>
      simp only [ih, liftRead]
      cases parse fuel rest with
      | none => rfl
      | some p =>
        simp only [Option.map_some, bind, Option.bind_some]
        cases parse fuel p.2 <;> rfl
    · rfl

theorem ofWords_eq_decode (b : List UInt32) : m.ofWords b = (decode b).map m.of := by
  unfold Meaning.ofWords decode
  rw [read_eq_parse]
  cases parse b.length b with
  | none => rfl
  | some p => obtain ⟨t, _ | _⟩ := p <;> rfl

end

mutual
theorem compiles_iff_fits (t : Rewrite) : (∃ b, compile t = some b) ↔ t.Fits := by
  cases t with
  | this | computed q | factTo factset q => simp [compile, Fits]
  | union first rest | inter first rest =>
    simp only [compile, Fits, countWord, ← compiles_iff_fits first, ← compilesEach_iff_fits rest]
    split <;> cases compile first <;> cases compileEach rest <;> simp [*]
  | excl base excluded =>
    simp only [compile, Fits, ← compiles_iff_fits base, ← compiles_iff_fits excluded]
    cases compile base <;> cases compile excluded <;> simp

theorem compilesEach_iff_fits (ts : List Rewrite) :
    (∃ b, compileEach ts = some b) ↔ FitsEach ts := by
  cases ts with
  | nil => simp [compileEach, FitsEach]
  | cons t ts =>
    simp only [compileEach, FitsEach, ← compiles_iff_fits t, ← compilesEach_iff_fits ts]
    cases compile t <;> cases compileEach ts <;> simp
end

mutual
theorem spells_length (t : Rewrite) (b : List UInt32) (h : Spells b t) :
    b.length ≤ 3 * t.size := by
  cases h with
  | this | computed q | factTo factset q => simp [size]
  | @union count a b first rest hc ha hb | @inter count a b first rest hc ha hb =>
    have := spells_length first a ha
    have := spellsEach_length rest b hb
    simp [size]
    omega
  | @excl a b base excluded ha hb =>
    have := spells_length base a ha
    have := spells_length excluded b hb
    simp [size]
    omega

theorem spellsEach_length (ts : List Rewrite) (b : List UInt32) (h : SpellsEach b ts) :
    b.length ≤ 3 * sizeEach ts := by
  cases h with
  | nil => simp
  | @cons a b t ts ha hb =>
    have := spells_length t a ha
    have := spellsEach_length ts b hb
    simp [sizeEach]
    omega
end

theorem size_pos (t : Rewrite) : 0 < t.size := by
  cases t <;> simp [size] <;> omega

theorem wordOf_wordBytes (w : UInt32) :
    wordOf (UInt8.ofNat (w.toNat / 16777216)) (UInt8.ofNat (w.toNat / 65536))
      (UInt8.ofNat (w.toNat / 256)) (UInt8.ofNat w.toNat) = w := by
  have := w.toNat_lt
  apply UInt32.toNat.inj
  simp only [wordOf, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem wordBytes_wordOf (a b c d : UInt8) : wordBytes (wordOf a b c d) = [a, b, c, d] := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  have e : (wordOf a b c d).toNat =
      a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
    rw [wordOf, UInt32.toNat_ofNat']
    omega
  simp only [wordBytes, e, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat.inj <;> rw [UInt8.toNat_ofNat'] <;> omega

theorem wordsOf_bytes (b : List UInt32) : wordsOf (bytes b) = some b := by
  induction b with
  | nil => rfl
  | cons w b ih =>
    simp only [bytes, wordBytes, List.cons_append, List.nil_append, wordsOf, ih, Option.map_some,
      wordOf_wordBytes]

theorem bytes_length (b : List UInt32) : (bytes b).length = 4 * b.length := by
  induction b with
  | nil => rfl
  | cons w b ih =>
    simp [bytes, wordBytes, ih]
    omega

theorem bytes_wordsOf (x : List UInt8) (b : List UInt32) (h : wordsOf x = some b) :
    bytes b = x := by
  fun_induction wordsOf x generalizing b with
  | case1 => cases h; rfl
  | case2 a b' c d rest ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨tail, ht, rfl⟩ := h
    simp [bytes, wordBytes_wordOf, ih tail ht]
  | case3 => cases h

end SungmaLang
