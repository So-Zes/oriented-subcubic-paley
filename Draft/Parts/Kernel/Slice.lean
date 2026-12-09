module

@[expose] public section

/-!
# Bit-sliced finite checks

A natural number below `2 ^ size rad` is a set of digit vectors (mixed radix `rad`): orientations
(radix 2), labels (radix 7), label lists (radix 14), …  A check is written once as a program over an
abstract algebra `Alg α`.  With `num rad : Alg Nat` the kernel evaluates it for all digit vectors at
once, with `sem d : Alg Prop` it is the statement for one digit vector `d`.  The macro `slice_rel`
proves that the first implies the second.

This file uses only the core library, so that tables load fast.
-/
namespace Seven.Slice

/-- arcs of the tournament on 0, …, 6: bit `7 a + b` is set iff `b - a ∈ {1, 2, 4}` modulo 7 -/
def arcT : Nat := 50775744452118

/-- the arc `a → b` as a proposition -/
def Arc (a b : Nat) : Prop := Nat.testBit arcT (7 * a + b) = true

instance (a b : Nat) : Decidable (Arc a b) := inferInstanceAs (Decidable (_ = _))

/-- 1 if `x` is in the set `D`, else 0 -/
def mem (D x : Nat) : Nat := Nat.land 1 (Nat.shiftRight D x)

/-- 1 if `a → b`, else 0 -/
def arcN (a b : Nat) : Nat := mem arcT (Nat.add (Nat.mul 7 a) b)

theorem mem_ne_zero {D x : Nat} : mem D x ≠ 0 ↔ D.testBit x = true := by
  have h : mem D x = 1 &&& (D >>> x) := rfl
  rw [h, Nat.testBit, bne_iff_ne]

theorem arcN_ne_zero {a b : Nat} : arcN a b ≠ 0 ↔ Arc a b := mem_ne_zero

/-! ## Digit vectors -/

/-- the number of digit vectors -/
def size : List Nat → Nat
  | [] => 1
  | b :: r => Nat.mul b (size r)

/-- the number of a digit vector; the first digit is the most significant one -/
def enc : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | _ :: r, d => d 0 * size r + enc r fun j => d (j + 1)

/-- all digits are in range -/
def Ok (rad : List Nat) (d : Nat → Nat) : Prop := ∀ j, j < rad.length → d j < rad.getD j 0

theorem Ok.tail {b : Nat} {r : List Nat} {d : Nat → Nat} (h : Ok (b :: r) d) : Ok r fun j => d (j + 1) := by
  intro j hj
  simpa using h (j + 1) (by simpa using hj)

theorem Ok.head {b : Nat} {r : List Nat} {d : Nat → Nat} (h : Ok (b :: r) d) : d 0 < b := by
  simpa using h 0 (by simp)

theorem enc_lt : ∀ {rad : List Nat} {d : Nat → Nat}, Ok rad d → enc rad d < size rad
  | [], _, _ => by simp [enc, size]
  | b :: r, d, h => by
    have h1 := enc_lt h.tail
    have h2 := h.head
    have h3 : size (b :: r) = b * size r := rfl
    have h4 : (d 0 + 1) * size r ≤ b * size r := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h4
    simp only [enc, h3]
    omega

/-- the set of all digit vectors -/
def ones (rad : List Nat) : Nat := Nat.sub (Nat.pow 2 (size rad)) 1

theorem ones_bit {rad : List Nat} {d : Nat → Nat} (h : Ok rad d) : (ones rad).testBit (enc rad d) = true := by
  have e : ones rad = 2 ^ size rad - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]
  simpa using enc_lt h

/-- copies of the block `v` of width `w` at the places `l ∈ D`, `l < k` -/
def copies (w v D : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.add (copies w v D k) (Nat.mul (mem D k) (Nat.shiftLeft v (Nat.mul k w)))

theorem mem_eq (D x : Nat) : mem D x = if D.testBit x then 1 else 0 := by
  have h : mem D x = (D >>> x) % 2 := by
    show 1 &&& (D >>> x) = _
    rw [Nat.and_comm, Nat.and_one_is_mod]
  rw [h, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (D >>> x) with e | e <;> rw [e] <;> rfl

theorem copies_succ (w v D k : Nat) : copies w v D (k + 1) =
    2 ^ (k * w) * (if D.testBit k then v else 0) + copies w v D k := by
  have h : copies w v D (k + 1) = copies w v D k + mem D k * (v <<< (k * w)) := rfl
  rw [h, mem_eq, Nat.shiftLeft_eq, Nat.add_comm]
  cases D.testBit k
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.zero_mul, Nat.mul_zero]
  · rw [ite_eq_left rfl, ite_eq_left rfl, Nat.one_mul, Nat.mul_comm]

theorem copies_lt {w v : Nat} (D : Nat) (hv : v < 2 ^ w) : ∀ k, copies w v D k < 2 ^ (k * w)
  | 0 => by simp [copies]
  | k + 1 => by
    have h := copies_lt D hv k
    rw [copies_succ, Nat.add_mul, Nat.one_mul, Nat.pow_add]
    have : (if D.testBit k then v else 0) + 1 ≤ 2 ^ w := by split <;> omega
    have := Nat.mul_le_mul_left (2 ^ (k * w)) this
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

theorem copies_bit {w v : Nat} (D : Nat) (hv : v < 2 ^ w) {t : Nat} (ht : t < w) {l : Nat} :
    ∀ {k}, l < k → (copies w v D k).testBit (l * w + t) = (D.testBit l && v.testBit t)
  | 0, h => by omega
  | k + 1, h => by
    rw [copies_succ, Nat.testBit_two_pow_mul_add _ (copies_lt D hv k)]
    by_cases c : l < k
    · have : (l + 1) * w ≤ k * w := Nat.mul_le_mul_right _ c
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [ite_eq_left (by omega), copies_bit D hv ht c]
    · have e : l = k := by omega
      subst e
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      cases D.testBit l <;> simp

/-- the set of digit vectors whose digit number `j` is in `D` -/
def dig : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | b :: r, 0, D => copies (size r) (ones r) D b
  | b :: r, j + 1, D => copies (size r) (dig r j D) (Nat.sub (Nat.pow 2 b) 1) b

theorem ones_lt (r : List Nat) : ones r < 2 ^ size r := by
  have e : ones r = 2 ^ size r - 1 := rfl
  have := Nat.two_pow_pos (size r)
  omega

theorem dig_lt : ∀ (rad : List Nat) (j D : Nat), dig rad j D < 2 ^ size rad
  | [], _, _ => by simp [dig, size]
  | _ :: r, 0, D => copies_lt D (ones_lt r) _
  | _ :: r, j + 1, D => copies_lt _ (dig_lt r j D) _

theorem dig_bit : ∀ {rad : List Nat} {d : Nat → Nat} {j : Nat} (D : Nat), Ok rad d → j < rad.length →
    (dig rad j D).testBit (enc rad d) = D.testBit (d j)
  | [], _, _, _, _, h => by simp at h
  | b :: r, d, 0, D, h, _ => by
    simp only [dig, enc]
    rw [copies_bit D (ones_lt r) (enc_lt h.tail) h.head, ones_bit h.tail, Bool.and_true]
  | b :: r, d, j + 1, D, h, hj => by
    simp only [dig, enc]
    have e : (Nat.sub (Nat.pow 2 b) 1) = 2 ^ b - 1 := rfl
    rw [copies_bit _ (dig_lt r j D) (enc_lt h.tail) h.head, dig_bit D h.tail (by simpa using hj), e,
      Nat.testBit_two_pow_sub_one]
    simp [h.head]

/-! ## Programs -/

/-- the operations of a check -/
structure Alg (α : Type) where
  and : α → α → α
  or : α → α → α
  not : α → α
  /-- there is a label -/
  ex : (Nat → α) → α
  /-- for all labels -/
  all : (Nat → α) → α
  /-- a condition on labels that are bound by the program: any number different from 0 -/
  when : Nat → α → α
  /-- the digit `j` is in the set `D` -/
  dig : Nat → Nat → α

def ex7 (f : Nat → Nat) : Nat :=
  Nat.lor (f 0) (Nat.lor (f 1) (Nat.lor (f 2) (Nat.lor (f 3) (Nat.lor (f 4) (Nat.lor (f 5) (f 6))))))

def all7 (f : Nat → Nat) : Nat :=
  Nat.land (f 0) (Nat.land (f 1) (Nat.land (f 2) (Nat.land (f 3) (Nat.land (f 4) (Nat.land (f 5) (f 6))))))

/-- evaluation for all digit vectors at once -/
noncomputable def num (rad : List Nat) : Alg Nat where
  and := Nat.land
  or := Nat.lor
  not a := Nat.xor (ones rad) a
  ex := ex7
  all := all7
  when b a := Nat.rec 0 (fun _ _ => a) b
  dig := Slice.dig rad

/-- the meaning for one digit vector -/
def sem (d : Nat → Nat) : Alg Prop where
  and := And
  or := Or
  not := Not
  ex P := ∃ x, x < 7 ∧ P x
  all P := ∀ x, x < 7 → P x
  when b P := b ≠ 0 ∧ P
  dig j D := D.testBit (d j) = true

/-- the bit of the digit vector `d` is set iff `P` -/
def Rel (rad : List Nat) (d : Nat → Nat) (a : Nat) (P : Prop) : Prop := a.testBit (enc rad d) = true ↔ P

section Rel
variable {rad : List Nat} {d : Nat → Nat}

theorem rel_and {a b : Nat} {P R : Prop} (h : Rel rad d a P) (k : Rel rad d b R) :
    Rel rad d ((num rad).and a b) ((sem d).and P R) := by
  have e : ((num rad).and a b).testBit (enc rad d) = (a.testBit (enc rad d) && b.testBit (enc rad d)) :=
    Nat.testBit_and _ _ _
  unfold Rel at *
  rw [e, Bool.and_eq_true, h, k]
  rfl

theorem rel_or {a b : Nat} {P R : Prop} (h : Rel rad d a P) (k : Rel rad d b R) :
    Rel rad d ((num rad).or a b) ((sem d).or P R) := by
  have e : ((num rad).or a b).testBit (enc rad d) = (a.testBit (enc rad d) || b.testBit (enc rad d)) :=
    Nat.testBit_or _ _ _
  unfold Rel at *
  rw [e, Bool.or_eq_true, h, k]
  rfl

theorem rel_not (ok : Ok rad d) {a : Nat} {P : Prop} (h : Rel rad d a P) :
    Rel rad d ((num rad).not a) ((sem d).not P) := by
  have e : ((num rad).not a).testBit (enc rad d) = (Bool.xor ((ones rad).testBit (enc rad d)) (a.testBit (enc rad d))) :=
    Nat.testBit_xor _ _ _
  unfold Rel at *
  rw [e, ones_bit ok, ← h]
  cases a.testBit (enc rad d) <;> simp [sem]

theorem rel_ex {f : Nat → Nat} {P : Nat → Prop} (h : ∀ x, Rel rad d (f x) (P x)) :
    Rel rad d ((num rad).ex f) ((sem d).ex P) := by
  have e : ((num rad).ex f).testBit (enc rad d) = ((f 0).testBit (enc rad d) || ((f 1).testBit (enc rad d) ||
      ((f 2).testBit (enc rad d) || ((f 3).testBit (enc rad d) || ((f 4).testBit (enc rad d) ||
      ((f 5).testBit (enc rad d) || (f 6).testBit (enc rad d))))))) := by
    show (f 0 ||| (f 1 ||| (f 2 ||| (f 3 ||| (f 4 ||| (f 5 ||| f 6)))))).testBit (enc rad d) = _
    simp only [Nat.testBit_or]
  unfold Rel at *
  rw [e]
  simp only [Bool.or_eq_true, h, sem]
  constructor
  · rintro (p | p | p | p | p | p | p)
    · exact ⟨0, by decide, p⟩
    · exact ⟨1, by decide, p⟩
    · exact ⟨2, by decide, p⟩
    · exact ⟨3, by decide, p⟩
    · exact ⟨4, by decide, p⟩
    · exact ⟨5, by decide, p⟩
    · exact ⟨6, by decide, p⟩
  · rintro ⟨x, hx, p⟩
    match x, hx with
    | 0, _ => exact Or.inl p
    | 1, _ => exact Or.inr (Or.inl p)
    | 2, _ => exact Or.inr (Or.inr (Or.inl p))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl p)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p))))
    | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl p)))))
    | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p)))))
    | n + 7, hx => omega

theorem rel_all {f : Nat → Nat} {P : Nat → Prop} (h : ∀ x, Rel rad d (f x) (P x)) :
    Rel rad d ((num rad).all f) ((sem d).all P) := by
  have e : ((num rad).all f).testBit (enc rad d) = ((f 0).testBit (enc rad d) && ((f 1).testBit (enc rad d) &&
      ((f 2).testBit (enc rad d) && ((f 3).testBit (enc rad d) && ((f 4).testBit (enc rad d) &&
      ((f 5).testBit (enc rad d) && (f 6).testBit (enc rad d))))))) := by
    show (f 0 &&& (f 1 &&& (f 2 &&& (f 3 &&& (f 4 &&& (f 5 &&& f 6)))))).testBit (enc rad d) = _
    simp only [Nat.testBit_and]
  unfold Rel at *
  rw [e]
  simp only [Bool.and_eq_true, h, sem]
  constructor
  · rintro ⟨p0, p1, p2, p3, p4, p5, p6⟩ x hx
    match x, hx with
    | 0, _ => exact p0
    | 1, _ => exact p1
    | 2, _ => exact p2
    | 3, _ => exact p3
    | 4, _ => exact p4
    | 5, _ => exact p5
    | 6, _ => exact p6
    | n + 7, hx => omega
  · intro p
    exact ⟨p 0 (by decide), p 1 (by decide), p 2 (by decide), p 3 (by decide), p 4 (by decide), p 5 (by decide),
      p 6 (by decide)⟩

theorem rel_when {b a : Nat} {P : Prop} (h : Rel rad d a P) :
    Rel rad d ((num rad).when b a) ((sem d).when b P) := by
  cases b with
  | zero =>
    have e : ((num rad).when 0 a) = 0 := rfl
    unfold Rel
    rw [e]
    simp [sem]
  | succ n =>
    have e : ((num rad).when (n + 1) a) = a := rfl
    unfold Rel at *
    rw [e, h]
    simp [sem]

theorem rel_dig (ok : Ok rad d) {j D : Nat} (hj : j < rad.length) :
    Rel rad d ((num rad).dig j D) ((sem d).dig j D) := by
  show (dig rad j D).testBit (enc rad d) = true ↔ D.testBit (d j) = true
  rw [dig_bit D ok hj]
end Rel

/-- use of a check for one digit vector -/
theorem use {rad : List Nat} {a : Nat} (ok : Nat.beq a (ones rad) = true) {d : Nat → Nat} (hd : Ok rad d)
    {P : Prop} (rel : Rel rad d a P) : P :=
  rel.1 (by rw [Nat.eq_of_beq_eq_true ok]; exact ones_bit hd)

/-! ## Edges with a variable direction -/

/-- an edge between labels `x`, `y`: `x → y` if digit `p` is 1, `y → x` if it is 0 -/
def edge {α : Type} (A : Alg α) (x y p : Nat) : α :=
  A.or (A.when (arcN x y) (A.dig p 2)) (A.when (arcN y x) (A.dig p 1))

theorem rel_edge {rad : List Nat} {d : Nat → Nat} (ok : Ok rad d) {x y p : Nat} (hp : p < rad.length) :
    Rel rad d (edge (num rad) x y p) (edge (sem d) x y p) :=
  rel_or (rel_when (rel_dig ok hp)) (rel_when (rel_dig ok hp))

/-- proves `Rel rad d (prog (num rad)) (prog (sem d))` after unfolding the program; `ok : Ok rad d` is needed -/
macro "slice_rel" ok:term : tactic => `(tactic| repeat' first
  | with_reducible apply Seven.Slice.rel_and | with_reducible apply Seven.Slice.rel_or
  | with_reducible apply Seven.Slice.rel_when | with_reducible apply Seven.Slice.rel_not $ok
  | (with_reducible apply Seven.Slice.rel_dig $ok; decide)
  | (with_reducible refine Seven.Slice.rel_ex fun _ => ?_) | (with_reducible refine Seven.Slice.rel_all fun _ => ?_)
  | (with_reducible apply Seven.Slice.rel_edge $ok <;> decide))

/-- the direction `s` of an edge is respected: `a → b` if `s`, else `b → a` -/
def Fit (s : Bool) (a b : Nat) : Prop := if s then Arc a b else Arc b a

instance (s : Bool) (a b : Nat) : Decidable (Fit s a b) := inferInstanceAs (Decidable (if s then _ else _))

theorem edge_fit {o : Nat → Bool} {x y p : Nat} (h : edge (sem fun j => (o j).toNat) x y p) : Fit (o p) x y := by
  have h' : (arcN x y ≠ 0 ∧ Nat.testBit 2 (o p).toNat = true) ∨ (arcN y x ≠ 0 ∧ Nat.testBit 1 (o p).toNat = true) := h
  unfold Fit
  cases e : o p
  · rw [e] at h'
    rcases h' with ⟨_, b⟩ | ⟨a, _⟩
    · exact absurd b (by decide)
    · show Arc y x
      exact arcN_ne_zero.1 a
  · rw [e] at h'
    rcases h' with ⟨a, _⟩ | ⟨_, b⟩
    · show Arc x y
      exact arcN_ne_zero.1 a
    · exact absurd b (by decide)

/-- orientation digits are in range -/
theorem ok_two (o : Nat → Bool) (m : Nat) : Ok (List.replicate m 2) fun j => (o j).toNat := by
  intro j hj
  rw [List.length_replicate] at hj
  have e : (List.replicate m 2).getD j 0 = 2 := by simp [hj]
  rw [e]
  show (o j).toNat < 2
  cases o j <;> decide

/-- `f` respects all edges of `E`, the directions are `o 0, o 1, …` -/
def Resp : List (Nat × Nat) → (Nat → Bool) → (Nat → Nat) → Prop
  | [], _, _ => True
  | e :: E, o, f => Fit (o 0) (f e.1) (f e.2) ∧ Resp E (fun j => o (j + 1)) f

/-- every orientation of the graph with the edges `E` has a map to the tournament -/
def Universal (E : List (Nat × Nat)) : Prop := ∀ o : Nat → Bool, ∃ f : Nat → Nat, (∀ v, f v < 7) ∧ Resp E o f

theorem getD_bound {l : List Nat} (h : ∀ x ∈ l, x < 7) (v : Nat) : l.getD v 0 < 7 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[v]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? e)

end Seven.Slice
