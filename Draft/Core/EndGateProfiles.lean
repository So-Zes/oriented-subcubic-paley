module

public import Draft.Core.EndGateCompute
public import Mathlib.Order.Basic

@[expose] public section

/-!
# Two levels of counting for a necklace

Fixing the tip colour leaves 49 possible pairs. The raw and projected
relations each have enough large slices to force an intersection at a
single tip colour. At that colour a second count forces a common pair.
-/

namespace Seven.EndGate.Profile
open Compute SlicedCounts

abbrev Plane (n : ℕ := 49) := C → Fin n → ℕ
abbrev Rel (n : ℕ := 49) := C → Fin n → Bool

def pop {n : ℕ} (p : Fin n → Bool) : ℕ := tally p (List.finRange n)

def large {n : ℕ} (p : Rel n) (m : ℕ) (z : C) : Bool := decide (m ≤ pop (p z))

def enough {n : ℕ} (p : Rel n) (m s : ℕ) : Prop := s ≤ pop (large p m)

def raw (p : Rel) := enough p 6 7 ∨ enough p 11 3
def crossed (p : Rel) := enough p 44 1 ∧ enough p 39 5

private theorem common {n a b : ℕ} {p q : Fin n → Bool} (hp : a≤pop p) (hq : b≤pop q) (cover : n<a+b) :
    ∃ i, p i=true ∧ q i=true := by
  obtain ⟨i,_,hit⟩ := meet_of_sum (List.finRange n) p q (by rw [List.length_finRange]; exact cover.trans_le (Nat.add_le_add hp hq))
  exact ⟨i,hit⟩

theorem common_on_tip {n : ℕ} {p q : Rel n} {a b s t : ℕ} (r : enough p a s) (j : enough q b t)
    (tips : 7<s+t) (pairs : n<a+b) : ∃ z i, p z i=true ∧ q z i=true := by
  obtain ⟨z,good,good'⟩ := common r j tips
  obtain ⟨i,hit⟩ := common (of_decide_eq_true good : a≤pop (p z)) (of_decide_eq_true good' : b≤pop (q z)) pairs
  exact ⟨z,i,hit⟩

theorem meet {p q : Rel} (hp : raw p) (hq : crossed q) : ∃ z i, p z i=true ∧ q z i=true := by
  rcases hp with everywhere | three
  · exact common_on_tip everywhere hq.1 (by decide) (by decide)
  · exact common_on_tip three hq.2 (by decide) (by decide)

def planes (mode : Mode) (back : Bool) (pass : Option Bool) (w : Width) : Plane :=
  let c := columns mode true back pass w
  fun z i => c z (coord (i.val/7)) (coord i.val)

/-- Binary counts of the admissible pairs, independently in each of the seven slices. -/
def levels {n : ℕ} (c : Plane n) : Vector (List ℕ) 7 :=
  Vector.ofFn fun z => counts ((List.finRange n).map (c z))

def height (full m s : ℕ) (d : Vector (List ℕ) 7) : ℕ :=
  ge full s (counts ((List.finRange 7).map fun z => ge full m d[z.val]))

private theorem level_val {n : ℕ} (values : Fin n → ℕ) (j : ℕ) :
    val j (counts ((List.finRange n).map values)) = pop (fun i => (values i).testBit j) := by
  simp only [counts_val,pop,tally,List.map_map,Function.comp_def]

private theorem level_bit {n j full : ℕ} (on : full.testBit j = true) (m : ℕ) (c : Plane n) (z : C) :
    (ge full m (levels c)[z.val]).testBit j = large (fun t i => (c t i).testBit j) m z := by
  apply Bool.eq_iff_iff.2
  simp only [ge_bit on,levels,Vector.getElem_ofFn,level_val,large,decide_eq_true_eq]

theorem height_bit {n j full : ℕ} (on : full.testBit j = true) (c : Plane n) (m s : ℕ) :
    (height full m s (levels c)).testBit j = true ↔ enough (fun z i => (c z i).testBit j) m s := by
  simp only [height,ge_bit on,level_val,level_bit on,enough]

def checkPlane (joined : Bool) (full : ℕ) (c : Plane) : Bool :=
  let d := levels c
  if joined then (height full 44 1 d &&& height full 39 5 d) == full
  else (height full 6 7 d ||| height full 11 3 d) == full

theorem raw_of_check {j full : ℕ} (on : full.testBit j = true) {c : Plane} (h : checkPlane false full c = true) :
    raw (fun z i => (c z i).testBit j) := by
  have eq := congrArg (fun m : ℕ => m.testBit j) (beq_iff_eq.1 h)
  simpa only [Nat.testBit_or,on,Bool.or_eq_true,height_bit on,raw] using eq

theorem crossed_of_check {j full : ℕ} (on : full.testBit j = true) {c : Plane} (h : checkPlane true full c = true) :
    crossed (fun z i => (c z i).testBit j) := by
  have eq := congrArg (fun m : ℕ => m.testBit j) (beq_iff_eq.1 h)
  simpa only [Nat.testBit_and,on,Bool.and_eq_true,height_bit on,crossed] using eq

def check (mode : Mode) (back : Bool) (pass : Option Bool) (w : Width) :=
  checkPlane pass.isSome (Slice.ones (rad w (last mode true))) (planes mode back pass w)

end Seven.EndGate.Profile
