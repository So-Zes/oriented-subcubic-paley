module

public import Draft.Core.OppositeData

@[expose] public section

/-!
# Boolean operations on sets of exterior labellings

Each request is an arrow between two coordinates or an inequality from
one coordinate to a prescribed path colour. Each patch contribution is a
rectangle of allowable exterior colours.
-/

namespace Seven.OppositeMarks

open CleanWindow

private def highDigit (b : Boundary) (j : ℕ) : ℕ := b.val / 7^(3-j) % 7

private theorem high_ok (b : Boundary) : Slice.Ok [7,7,7,7] (highDigit b) := by
  intro j hj
  change j<4 at hj
  interval_cases j <;> exact Nat.mod_lt _ (by decide)

private theorem high_index (b : Boundary) : Slice.enc [7,7,7,7] (highDigit b)=b.val := by
  change b.val/343%7*343 + (b.val/49%7*49 + (b.val/7%7*7 + (b.val/1%7*1 + 0)))=b.val
  have bound := b.isLt
  omega

private theorem plane_as_digit (pos : Axis) : ∀ c : Colour,
    plane pos c=Slice.dig [7,7,7,7] (3-pos.position) (2^c.val) := by
  cases pos <;> decide +kernel

theorem bit_plane (pos : Axis) (c : Colour) (b : Boundary) :
    (plane pos c).testBit b.val = true ↔ coord b pos = c := by
  rw [plane_as_digit,← high_index b,Slice.dig_bit _ (high_ok b) (by cases pos <;> decide),
    Nat.testBit_two_pow,decide_eq_true_eq,Fin.ext_iff]
  cases pos <;> exact eq_comm

def unite {V : Type*} (f : V → ℕ) : List V → ℕ
  | [] => 0
  | a :: r => f a ||| unite f r

theorem bit_unite {V : Type*} (f : V → ℕ) (l : List V) (i : ℕ) :
    (unite f l).testBit i = true ↔ ∃ x ∈ l, (f x).testBit i = true := by
  induction l with
  | nil => simp [unite]
  | cons x xs ih => simp [unite,Nat.testBit_or,ih]

def arcBit (s : Bool) (u v : Colour) :=
  if s then Slice.arcT.testBit (7*u.val + v.val) else Slice.arcT.testBit (7*v.val + u.val)

theorem arcBit_spec {s : Bool} {u v : Colour} : arcBit s u v = true ↔ incident s u v := by
  cases s
  · exact (palette_arc_iff v u).trans incident_false.symm
  · exact (palette_arc_iff u v).trans incident_true.symm

def colours (pos : Axis) (good : Colour → Bool) :=
  unite (fun c => if good c then plane pos c else 0) (List.finRange 7)

theorem bit_colours {pos : Axis} {b : Boundary} {good : Colour → Bool} :
    (colours pos good).testBit b.val = true ↔ good (coord b pos) = true := by
  rw [colours,bit_unite]
  constructor
  · rintro ⟨c,_,hit⟩
    by_cases g : good c = true
    · have eq := (bit_plane pos c b).1 (by simpa only [g,ite_true] using hit)
      exact eq ▸ g
    · simp [g] at hit
  · intro g
    exact ⟨coord b pos,List.mem_finRange _,by simp [g,bit_plane]⟩

private theorem ray_eq : ∀ pos sign label, rayCode pos sign label = colours pos (arcBit sign label) := by
  intro pos
  cases pos <;> decide +kernel

abbrev ray := rayCode

theorem bit_ray {pos : Axis} {sign : Bool} {label : Colour} {b : Boundary} : (ray pos sign label).testBit b.val = true ↔
    incident sign label (coord b pos) := by
  rw [ray,ray_eq,bit_colours,arcBit_spec]

def different (pos : Axis) (t : Colour) := colours pos fun c => c != t

theorem bit_different {pos : Axis} {t : Colour} {b : Boundary} : (different pos t).testBit b.val = true ↔ coord b pos ≠ t :=
  bit_colours.trans bne_iff_ne

def arrow (i j : Axis) := unite (fun c => plane i c &&& ray j true c) (List.finRange 7)

theorem bit_arrow {i j : Axis} {b : Boundary} : (arrow i j).testBit b.val = true ↔ paley (coord b i) (coord b j) := by
  rw [arrow,bit_unite]
  simp only [List.mem_finRange, true_and, Nat.testBit_and, Bool.and_eq_true, bit_plane, bit_ray,
    incident_true]
  constructor
  · rintro ⟨a,e,edge⟩
    exact e ▸ edge
  · intro edge
    exact ⟨_,rfl,edge⟩

def full := 2^2401 - 1

theorem bit_full (b : Boundary) : full.testBit b.val = true := by
  rw [full,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true b.isLt

end Seven.OppositeMarks
