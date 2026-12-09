module

public import Draft.Core.GateStarPaintable

@[expose] public section

/-! # Relabelling all six colours of a biclique by a Paley automorphism

The scale factors 1, 2 and 4 preserve the directed tournament. An exterior
digit records a sign, one colour or a pair of colours. Relabelling changes
the colours in the digit and fixes the sign. The inverse permutation of
the hub triple works simultaneously at each of the three private stars.
-/

namespace Seven.GateStar.Palette

open GateTable

def scale (k : Fin 3) (x : Nat) : Nat := (#[1,2,4][k.val]! * x) % 7

def unscale (k : Fin 3) (x : Nat) : Nat := (#[1,4,2][k.val]! * x) % 7

def choose (d : Nat) : Fin 3 := #[0,0,2,0,1,1,2][d%7]!

def representatives : Nat := 0x2c58b162c58b

def changed (tag : Nat) (normal : Bool) (k : Fin 3) (d : Nat) : Nat :=
  match tag%3 with
  | 0 => 0
  | 1 => if normal then d else 7*(d/7)+scale k d
  | _ => 7*scale k (d/7)+scale k d

def signed (s : Shape) : Prop := s.a < 6 ∧ s.b < 6 ∧ s.c < 6

def tag (s : Shape) : Nat → Nat
  | 0 => s.a
  | 1 => s.b
  | _ => s.c

def flag (s : Shape) (n : Bool) : Nat → Bool
  | 0 => n
  | 1 => n && (s.a%3==0)
  | _ => n && (s.a%3==0) && (s.b%3==0)

private theorem three : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide +kernel

private theorem small {s : Shape} (hs : signed s) (j : Fin 3) : tag s j < 6 := by
  rcases three j with rfl | rfl | rfl
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

private theorem base (s : Shape) (n : Bool) (j : Fin 3) :
    (s.bases n).getD j.val 0 = states (tag s j) (flag s n j) := by
  rcases three j with rfl | rfl | rfl <;> rfl

private theorem within {s : Shape} {n : Bool} {w : Nat} (hw : w < Slice.size (s.bases n)) (j : Fin 3) :
    fetch (s.bases n) w j < states (tag s j) (flag s n j) := by
  rw [← base s n j]
  exact fetch_ok hw j.val j.isLt

private theorem bounds : ∀ (t : Fin 6) (n : Bool) (k : Fin 3) (d : Fin (states t n)),
    changed t n k d < states t n := by decide +kernel

private theorem selected : ∀ (t : Fin 6) (n : Bool) (d : Fin (states t n)),
    representatives.testBit (changed t n (choose d) d) = true := by decide +kernel

private theorem edge : ∀ (t : Fin 6) (n : Bool) (k : Fin 3) (d : Fin (states t n)) (i h : Fin 7),
    (labels t i h).testBit (stretch t (changed t n k d) n) =
    (labels t (unscale k i) (unscale k h)).testBit (stretch t d n) := by decide +kernel

def digits (s : Shape) (n : Bool) (k : Fin 3) (w j : Nat) : Nat :=
  changed (tag s j) (flag s n j) k (fetch (s.bases n) w j)

private theorem digits_ok {s : Shape} (hs : signed s) {n : Bool} {w : Nat}
    (hw : w < Slice.size (s.bases n)) (k : Fin 3) : Slice.Ok (s.bases n) (digits s n k w) := by
  intro j hj
  let p : Fin 3 := ⟨j,hj⟩
  change digits s n k w p.val < (s.bases n).getD p.val 0
  rw [base]
  exact bounds ⟨tag s p,small hs p⟩ (flag s n p) k ⟨_,within hw p⟩

def word (s : Shape) (n : Bool) (k : Fin 3) (w : Nat) : Nat :=
  Slice.enc (s.bases n) (digits s n k w)

theorem word_lt {s : Shape} (hs : signed s) {n : Bool} {w : Nat}
    (hw : w < Slice.size (s.bases n)) (k : Fin 3) : word s n k w < Slice.size (s.bases n) :=
  Slice.enc_lt (digits_ok hs hw k)

private theorem recover {bs : List Nat} {d : Nat → Nat} (ok : Slice.Ok bs d) {j : Nat} (hj : j < bs.length) :
    fetch bs (Slice.enc bs d) j = d j := by
  induction bs generalizing d j with
  | nil => simp at hj
  | cons b bs ih =>
    have tail := Slice.enc_lt ok.tail
    cases j with
    | zero =>
      change (d 0 * Slice.size bs + _) / Slice.size bs = d 0
      rw [Nat.mul_comm (d 0), Nat.mul_add_div (by omega), Nat.div_eq_of_lt tail, Nat.add_zero]
    | succ j =>
      change fetch bs ((d 0 * Slice.size bs + _) % Slice.size bs) j = _
      rw [Nat.mul_add_mod_of_lt tail]
      exact ih ok.tail (by simpa using hj)

def hub (k : Fin 3) (h : Nat) : Nat :=
  49*unscale k (h/49)+7*unscale k (h/7%7)+unscale k (h%7)

private theorem hub_small : ∀ (k : Fin 3) (h : Fin 343), hub k h < 343 := by decide +kernel

private theorem hub_reads : ∀ (k : Fin 3) (h : Fin 343) (j : Fin 3),
    fetch [7,7,7] (hub k h) j = unscale k (fetch [7,7,7] h j) := by decide +kernel

private def fits (s : Shape) (n : Bool) (w h i : Nat) (j : Fin 3) : Prop :=
  (labels (tag s j) i (fetch [7,7,7] h j)).testBit
    (stretch (tag s j) (fetch (s.bases n) w j) (flag s n j)) = true

private theorem local_iff (s : Shape) (n : Bool) (w h i : Nat) :
    s.Local n w h i ↔ ∀ j : Fin 3, fits s n w h i j := by
  constructor
  · rintro ⟨ha,hb,hc⟩ j
    rcases three j with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · exact fun all => ⟨all 0,all 1,all 2⟩

private theorem hub_colour {h : Nat} (hh : h < 343) (j : Fin 3) : fetch [7,7,7] h j < 7 := by
  have bound := fetch_ok (bs := [7,7,7]) hh j.val j.isLt
  rcases three j with rfl | rfl | rfl <;> exact bound

/-- The same inverse relabelling of the three common hubs works for every star. -/
theorem pull {s : Shape} (hs : signed s) {n : Bool} {w h i : Nat} (hw : w < Slice.size (s.bases n))
    (hh : h < 343) (hi : i < 7) (k : Fin 3) (f : s.Local n (word s n k w) h i) :
    s.Local n w (hub k h) (unscale k i) := by
  apply (local_iff ..).2
  intro j
  have old := (local_iff ..).1 f j
  unfold fits at old ⊢
  rw [word,recover (digits_ok hs hw k) j.isLt] at old
  rw [show fetch [7,7,7] (hub k h) j = _ from hub_reads k ⟨h,hh⟩ j]
  exact (edge ⟨tag s j,small hs j⟩ (flag s n j) k ⟨_,within hw j⟩
    ⟨i,hi⟩ ⟨_,hub_colour hh j⟩).symm.trans old

theorem hub_lt {h : Nat} (hh : h < 343) (k : Fin 3) : hub k h < 343 := hub_small k ⟨h,hh⟩

theorem colour_lt (k : Fin 3) (i : Nat) : unscale k i < 7 := Nat.mod_lt _ (by decide)

/-- Scaling by the multiplier chosen at one specified port makes its digit canonical. -/
theorem canonical {s : Shape} (hs : signed s) {n : Bool} {w : Nat} (hw : w < Slice.size (s.bases n)) (j : Fin 3) :
    let k := choose (fetch (s.bases n) w j)
    representatives.testBit (fetch (s.bases n) (word s n k w) j) = true := by
  dsimp only
  rw [word,recover (digits_ok hs hw _) j.isLt]
  exact selected ⟨tag s j,small hs j⟩ (flag s n j) ⟨_,within hw j⟩

end Seven.GateStar.Palette
