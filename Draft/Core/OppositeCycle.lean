module

public import Draft.Core.OppositePlanes

@[expose] public section

/-!
# The local pentagon and hexagon around an opposite pair of requests

Coordinates q,r are the exterior contacts of the two ends of the opposite
arcs. The other two coordinates are the surviving tree sites. A bit in
the local table supplies an actual directed-cycle colouring with the
specified colours at both ends of the intervening path.
-/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

/-- Each constructor selects precisely one of the rows of the tables in §11. -/
inductive Mode where
  | pent (source qOut rOut : Bool)
  | v2 (qOut rOut : Bool)
  | v1InIn | v1InOut | v1OutIn | leaf
  deriving DecidableEq

def Mode.qOut : Mode → Bool
  | .pent _ q _ | .v2 q _ => q
  | .v1OutIn | .leaf => true
  | .v1InIn | .v1InOut => false

def Mode.rOut : Mode → Bool
  | .pent _ _ r | .v2 _ r => r
  | .v1InOut | .leaf => true
  | .v1InIn | .v1OutIn => false

def Mode.pentagon : Mode → Bool
  | .pent .. => true
  | _ => false

abbrev Contact := Bool × ℕ

def Mode.start : Mode → Contact
  | .pent source .. => (!source,4)
  | .leaf => (false,2)
  | _ => (true,1)

def Mode.finish : Mode → Contact
  | .pent .. | .leaf => (true,1)
  | .v2 .. => (false,5)
  | _ => (true,4)

def Mode.third : Mode → Contact
  | .leaf => (true,4)
  | _ => (false,2)

def Mode.fourth : Mode → Option Contact
  | .pent .. => none
  | .v2 .. => some (true,4)
  | _ => some (false,5)

def label (c j : ℕ) : Colour := ⟨((c >>> (3*j)) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def ring (p : Bool) (a : ℕ → Colour) : Prop :=
  paley (a 0) (a 1) ∧ paley (a 1) (a 2) ∧ paley (a 2) (a 3) ∧ paley (a 3) (a 4) ∧
    if p then paley (a 4) (a 0) else paley (a 4) (a 5) ∧ paley (a 5) (a 0)

private def ringCheck (p : Bool) (c : ℕ) : Bool :=
  let a := label c
  arcBit true (a 0) (a 1) && arcBit true (a 1) (a 2) && arcBit true (a 2) (a 3) &&
    arcBit true (a 3) (a 4) && (if p then arcBit true (a 4) (a 0) else
    arcBit true (a 4) (a 5) && arcBit true (a 5) (a 0))

private theorem five_checked : cycle5.all (ringCheck true) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem six_checked : cycle6.all (ringCheck false) = true := by decide +kernel

def cycles (p : Bool) := if p then cycle5 else cycle6

theorem ring_of_mem {p : Bool} {c : ℕ} (hm : c ∈ cycles p) : ring p (label c) := by
  cases p
  · have ok := List.all_eq_true.1 six_checked c hm
    simpa [ringCheck,ring,arcBit_spec,and_assoc] using ok
  · have ok := List.all_eq_true.1 five_checked c hm
    simpa [ringCheck,ring,arcBit_spec,and_assoc] using ok

def touch (a : ℕ → Colour) (t : Contact) (x : Colour) := incident t.1 (a t.2) x

/-- The local cycle, both path incidences and all the surviving contacts. -/
structure Coloured (m : Mode) (b : Boundary) (x y : Colour) (a : ℕ → Colour) : Prop where
  cycle : ring m.pentagon a
  start : touch a m.start x
  finish : touch a m.finish y
  q : incident m.qOut (a 0) (coord b .q)
  r : incident m.rOut (a 3) (coord b .r)
  z : touch a m.third (coord b .z)
  h : ∀ t, m.fourth = some t → touch a t (coord b .h)

def outside (m : Mode) (a : ℕ → Colour) : ℕ :=
  ray .q m.qOut (a 0) &&& ray .r m.rOut (a 3) &&& ray .z m.third.1 (a m.third.2) &&&
    match m.fourth with
    | none => full
    | some t => ray .h t.1 (a t.2)

def tile (m : Mode) (x y : Colour) (c : ℕ) : ℕ :=
  let a := label c
  if arcBit m.start.1 (a m.start.2) x && arcBit m.finish.1 (a m.finish.2) y then outside m a else 0

def available (m : Mode) (x y : Colour) := unite (tile m x y) (cycles m.pentagon)

theorem available_sound {m : Mode} {x y : Colour} {b : Boundary}
    (ok : (available m x y).testBit b.val = true) : ∃ a, Coloured m b x y a := by
  obtain ⟨c,mem,hit⟩ := (bit_unite ..).1 ok
  dsimp only [tile] at hit
  split at hit
  next permitted =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.1 permitted
    simp only [outside,Nat.testBit_and,Bool.and_eq_true,bit_ray] at hit
    obtain ⟨⟨⟨q,r⟩,z⟩,h⟩ := hit
    refine ⟨label c,ring_of_mem mem,arcBit_spec.1 first,arcBit_spec.1 last,q,r,z,?_⟩
    intro t same
    rw [same] at h
    exact bit_ray.1 h
  next => simp at hit

/-- The requests on the exterior shore, expressed as a bit set. -/
def needs (m : Mode) (last : Colour) : ℕ :=
  match m with
  | .pent src false true => if src then arrow .z .q else arrow .r .z
  | .pent _ true false => arrow .r .q
  | .pent _ _ _ => arrow .q .r
  | .v2 qo ro => different .q (if qo then last else 0) &&&
      (if ro then arrow .r .z else arrow .h .r)
  | .v1InIn => different .q 0 &&& different .r last
  | .v1InOut => arrow .h .q
  | .v1OutIn => arrow .z .r
  | .leaf => arrow .q .h

end Seven.OppositeMarks
