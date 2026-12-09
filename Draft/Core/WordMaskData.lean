module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Finite Paley colour masks and the arithmetic definitions used by the path tables. -/

namespace Seven.CleanWindow

abbrev Colour := Fin 7

abbrev Mask := Fin 128

def chunk (v j : ℕ) : Mask := ⟨(v >>> (7*j)) % 128, Nat.mod_lt _ (by decide)⟩

def bit (m : Mask) (a : Colour) : Bool := m.val.testBit a.val

def row (a : Colour) := chunk 50775744452118 a.val

def pre (m : Mask) := chunk
  528294531135665246352338036936534601929483892414582015288619029352796481856633833717732330708716367549425382430572251571256823844848248385841399462850490417885542307054186162590534226852442495732189411838091639914837469688354398900636592546675264516689820054107809149952 m.val

def markMask (i : Fin 21) := chunk 174169349577065170687554187872797093442869151 i.val

def meet (m n : Mask) : Mask := ⟨m.val &&& n.val, Nat.lt_of_le_of_lt Nat.and_le_left m.isLt⟩

def single (a : Colour) : Mask := ⟨2^a.val, (Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt)⟩

@[simp] theorem bit_meet {m n : Mask} {a : Colour} :
    bit (meet m n) a = true ↔ bit m a = true ∧ bit n a = true := by
  simp [bit,meet,Nat.testBit_and]

end Seven.CleanWindow

namespace Seven.AlternatingPath

open CleanWindow

/-- Out-neighbours of the current colour set. -/
def post (m : Mask) := chunk
  528294531135665246352339784889842920854116756631629732167045737561368446271476528838544989905485158301180232265838471719790673420803288984005144745536729373573167462004746946187120918020814762262867059210126342362950388894839325608984846939685826579463421074523212679936 m.val

def portMask (out : Bool) (t : Colour) : Mask := if out then pre (single t) else row t

def includes (big small : Mask) : Bool := (small.val &&& big.val) == small.val

theorem includes_sound {big small : Mask} (h : includes big small = true) {x : Colour}
    (bit_x : bit small x = true) : bit big x = true := by
  have e := congrArg (fun n : ℕ => n.testBit x.val) (show small.val &&& big.val = small.val from beq_iff_eq.1 h)
  change small.val.testBit x.val = true at bit_x
  change big.val.testBit x.val = true
  simpa only [Nat.testBit_and,bit_x,Bool.true_and] using e

end Seven.AlternatingPath

namespace Seven.OneOpen

open CleanWindow

abbrev Slot := Fin 3

abbrev Letter := Fin 28

def arm (j : Slot) : Colour := ⟨2^j.val % 7,Nat.mod_lt _ (by decide)⟩

def side (w : ℕ) := w.testBit 21

def previous (w : ℕ) := w.testBit 22

def rowAt (w : ℕ) (j : Slot) := chunk w j.val

def pinned (l : Letter) : Bool := decide (21 ≤ l.val)

def join (a b : Mask) : Mask := ⟨a.val ||| b.val,Nat.or_lt_two_pow (n := 7) a.isLt b.isLt⟩

@[simp] theorem bit_join {a b : Mask} {x : Colour} : bit (join a b) x = true ↔ bit a x = true ∨ bit b x = true := by
  simp [bit,join,Nat.testBit_or]

def sweep (s : Bool) (m : Mask) := if s then AlternatingPath.post m else pre m

def neighbourhood (s : Bool) (c : Colour) := AlternatingPath.portMask (!s) c

def palette (t : Bool) (l : Letter) : Mask :=
  if h : l.val < 21 then markMask ⟨l.val,h⟩ else neighbourhood t ⟨l.val-21,by omega⟩

def startRows (t : Bool) (h : Fin 21) (j : Slot) := sweep t (meet (neighbourhood true (arm j)) (markMask h))

def nextRows (w : ℕ) (l : Letter) (j : Slot) := sweep (!(side w)) (meet (rowAt w j) (palette (side w) l))

/-- Each successful record certifies a subset of each of the three actual
fronts, with the same type and an admissible preceding pin flag. -/
def check (w : ℕ) (t p : Bool) (U : Slot → Mask) : Bool :=
  (side w == t) && (!(previous w) || p) && (List.finRange 3).all fun j => AlternatingPath.includes (U j) (rowAt w j)

def closing (r : Colour) (j : Slot) : Mask :=
  sweep false (meet (neighbourhood true (arm j)) (neighbourhood false r))

def collected (w : ℕ) (last : Slot → Mask) : Mask :=
  join (meet (rowAt w 0) (last 0)) (join (meet (rowAt w 1) (last 1)) (meet (rowAt w 2) (last 2)))

def large (m : Mask) : Bool := (340282366841709086876648775970793777280 : ℕ).testBit m.val

end Seven.OneOpen
