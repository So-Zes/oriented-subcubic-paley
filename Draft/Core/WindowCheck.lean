module

public import Draft.Core.WindowMasks

@[expose] public section

/-!
# Checking a five-site window

The outgoing row at site four is based at zero after translating the old
map. If a boundary origin also meets one of the three middle sites, its
new colour from that site is used instead. A whole seven-bit mask of
initial origin colours is verified at once.
-/

namespace Seven.CleanWindow

private def anyOf {V : Type*} (f : V → ℕ) : List V → ℕ
  | [] => 0
  | x :: xs => f x ||| anyOf f xs

private theorem anyOf_bit {V : Type*} (f : V → ℕ) (xs : List V) (j : ℕ) :
    (anyOf f xs).testBit j = true ↔ ∃ x ∈ xs, (f x).testBit j = true := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih => simp [anyOf,Nat.testBit_or,ih]

private def endMask (left right : Bool) (p q r : Mask × Colour) (z : Colour) : ℕ :=
  if bit (row (if right then p.2 else 0)) z then
    let ok := entries p.1 q.1 r.1 z
    if left then (if bit ok r.2 then 127 else 0) else ok.val
  else 0

private theorem bit_full (x : Colour) : (127 : ℕ).testBit x.val = true := by
  exact (by decide +kernel : ∀ i : Colour, (127 : ℕ).testBit i.val = true) x

private theorem endMask_sound {p q r : Mask × Colour} {left right : Bool} {z a : Colour}
    (ok : (endMask left right p q r z).testBit a.val = true) :
    paley (if right then p.2 else 0) z ∧ bit (entries p.1 q.1 r.1 z) (if left then r.2 else a) = true := by
  by_cases ex : bit (row (if right then p.2 else 0)) z = true
  · refine ⟨bit_row.1 ex, ?_⟩
    rw [endMask,ite_eq_left ex] at ok
    cases left
    · exact ok
    · change bit (entries p.1 q.1 r.1 z) r.2 = true
      by_contra h
      simp [h] at ok
  · simp only [endMask,ite_eq_right ex,Nat.zero_testBit,Bool.false_eq_true] at ok

def win (left right : Bool) (o₁ o₂ o₃ : Origin) : ℕ :=
  anyOf (fun p => anyOf (fun q => anyOf (fun r =>
    anyOf (endMask left right p q r) [0,1,2,3,4,5,6]) o₃.options) o₂.options) o₁.options

/-- Choices of colours at the three middle origins and at the exit. The
path through the three middle sites is allowed to depend on the entry. -/
def Ready (left right : Bool) (o₁ o₂ o₃ : Origin) (a : Colour) : Prop :=
  ∃ p ∈ o₁.options, ∃ q ∈ o₂.options, ∃ r ∈ o₃.options, ∃ z, paley (if right then p.2 else 0) z ∧
    ∀ x, paley (if left then r.2 else a) x → ∃ b c d,
      bit p.1 b = true ∧ bit q.1 c = true ∧ bit r.1 d = true ∧
        paley x b ∧ paley b c ∧ paley c d ∧ paley d z

theorem ready_of_win {left right : Bool} {o₁ o₂ o₃ : Origin} (a : Colour)
    (cert : win left right o₁ o₂ o₃ = 127) : Ready left right o₁ o₂ o₃ a := by
  have hit : (win left right o₁ o₂ o₃).testBit a.val = true := cert ▸ bit_full a
  simp only [win,anyOf_bit] at hit
  obtain ⟨p,hp,q,hq,r,hr,z,_,hz⟩ := hit
  obtain ⟨exitColour,start⟩ := endMask_sound hz
  exact ⟨p,hp,q,hq,r,hr,z,exitColour,fun _ h => path_of_entry start h⟩

def decode (i : Fin 28) : Origin :=
  if h : i.val < 21 then .marked ⟨i.val,h⟩ else .double ⟨i.val-21,by omega⟩

theorem decode_surjective : Function.Surjective decode := by
  rintro (i | h)
  · exact ⟨⟨i.val, by omega⟩,by simp [decode,i.isLt]⟩
  · exact ⟨⟨h.val+21,by omega⟩,by simp [decode]⟩

/-- A true overlap flag is legal only at a double origin. -/
def validWin (first second third : Fin 28) (left right : Bool) : Bool :=
  (left && !(decode third).flexible) || (right && !(decode first).flexible) ||
    (win left right (decode first) (decode second) (decode third) == 127)

def rowCheck (i : Fin 28) : Bool :=
  (List.finRange 28).all fun j => (List.finRange 28).all fun k =>
    validWin i j k false false && validWin i j k false true &&
      validWin i j k true false && validWin i j k true true

theorem ready_of_table (check : ∀ i : Fin 28, rowCheck i = true) {left right : Bool}
    (o₁ o₂ o₃ : Origin) (a : Colour) (hl : left = true → o₃.flexible = true)
    (hr : right = true → o₁.flexible = true) : Ready left right o₁ o₂ o₃ a := by
  obtain ⟨i,rfl⟩ := decode_surjective o₁
  obtain ⟨j,rfl⟩ := decode_surjective o₂
  obtain ⟨k,rfl⟩ := decode_surjective o₃
  have all := List.all_eq_true.1 (List.all_eq_true.1 (check i) j (List.mem_finRange j)) k (List.mem_finRange k)
  simp only [Bool.and_eq_true] at all
  apply ready_of_win
  cases left <;> cases right <;>
    simp_all [validWin]

end Seven.CleanWindow
