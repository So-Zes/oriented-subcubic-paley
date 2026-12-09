module

public import Draft.Core.EndGateProfiles

@[expose] public section

/-!
# Ordinary ends counted on the seven difference diagonals

For a fixed difference d, the two free colours are b+d and b. There
are seven possibilities on each such diagonal. The three alternatives
for a raw cap and the two bounds for a projected cap give a common
difference and then a common pair.
-/

namespace Seven.EndGate.Diagonal
open Compute Profile

def raw (p : Rel 7) :=
  enough p 6 1 ∨ (enough p 2 2 ∧ enough p 4 1) ∨ (enough p 2 3 ∧ enough p 3 1)

def crossed (p : Rel 7) := enough p 2 7 ∧
  (enough p 4 7 ∨ enough p 6 6) ∧ (enough p 5 7 ∨ enough p 6 5)

theorem meet {p q : Rel 7} (r : raw p) (j : crossed q) : ∃ d b, p d b=true ∧ q d b=true := by
  rcases r with six | ⟨two,four⟩ | ⟨three,big⟩
  · exact common_on_tip six j.1 (by decide) (by decide)
  · rcases j.2.1 with all | several
    · exact common_on_tip four all (by decide) (by decide)
    · exact common_on_tip two several (by decide) (by decide)
  · rcases j.2.2 with all | several
    · exact common_on_tip big all (by decide) (by decide)
    · exact common_on_tip three several (by decide) (by decide)

def planes (long back : Bool) (pass : Option Bool) (w : Width) : Plane 7 :=
  let c := columns .plain long back pass w
  fun d b => c 0 (b+d) b

def checkPlane (joined : Bool) (full : ℕ) (c : Plane 7) : Bool :=
  let d := levels c
  let ge := fun a b => height full a b d
  if joined then (ge 2 7 &&& ((ge 4 7 ||| ge 6 6) &&& (ge 5 7 ||| ge 6 5))) == full
  else (ge 6 1 ||| ((ge 2 2 &&& ge 4 1) ||| (ge 2 3 &&& ge 3 1))) == full

theorem raw_of_check {j full : ℕ} (on : full.testBit j=true) {c : Plane 7} (h : checkPlane false full c=true) :
    raw (fun d b => (c d b).testBit j) := by
  have eq := congrArg (fun m : ℕ => m.testBit j) (beq_iff_eq.1 h)
  simpa only [Nat.testBit_or,Nat.testBit_and,on,Bool.or_eq_true,Bool.and_eq_true,height_bit on,raw] using eq

theorem crossed_of_check {j full : ℕ} (on : full.testBit j=true) {c : Plane 7} (h : checkPlane true full c=true) :
    crossed (fun d b => (c d b).testBit j) := by
  have eq := congrArg (fun m : ℕ => m.testBit j) (beq_iff_eq.1 h)
  simpa only [Nat.testBit_or,Nat.testBit_and,on,Bool.or_eq_true,Bool.and_eq_true,height_bit on,crossed] using eq

def check (long back : Bool) (pass : Option Bool) (w : Width) :=
  checkPlane pass.isSome (Slice.ones (rad w (last .plain long))) (planes long back pass w)

end Seven.EndGate.Diagonal
