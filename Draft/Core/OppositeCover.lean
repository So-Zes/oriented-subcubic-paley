module

public import Draft.Core.OppositeLookup
public import Draft.Core.PathStateClosure

@[expose] public section

/-!
# Combining the local colourings with an arbitrary intervening path

A table row contains every exterior labelling covered by at least one
admissible ordered pair of path-end colours. Inclusion of the required
labellings yields compatible colourings of both parts.
-/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

def Mode.endOut : Mode → Bool
  | .v2 .. => true
  | _ => false

def Request (m : Mode) (last : Colour) (b : Boundary) : Prop :=
  let q := coord b .q
  let r := coord b .r
  let z := coord b .z
  let h := coord b .h
  match m with
  | .pent src false true => if src then paley z q else paley r z
  | .pent _ true false => paley r q
  | .pent _ _ _ => paley q r
  | .v2 qo ro => q ≠ (if qo then last else 0) ∧ (if ro then paley r z else paley h r)
  | .v1InIn => q ≠ 0 ∧ r ≠ last
  | .v1InOut => paley h q
  | .v1OutIn => paley z r
  | .leaf => paley q h

theorem request_bit {m : Mode} {last : Colour} {b : Boundary} (h : Request m last b) :
    (needs m last).testBit b.val = true := by
  cases m with
  | pent s qo ro => cases s <;> cases qo <;> cases ro <;> exact bit_arrow.2 h
  | v2 qo ro =>
    cases qo <;> cases ro <;> simp only [needs,Nat.testBit_and] <;>
      exact Bool.and_eq_true_iff.2 ⟨bit_different.2 h.1, bit_arrow.2 h.2⟩
  | v1InIn =>
    simp only [needs,Nat.testBit_and]
    exact Bool.and_eq_true_iff.2 ⟨bit_different.2 h.1,bit_different.2 h.2⟩
  | v1InOut | v1OutIn | leaf => exact bit_arrow.2 h

def covered (m : Mode) (w : ℕ) : ℕ :=
  unite (fun x : Colour => unite (fun y : Colour =>
    if bit (chunk w x.val) y then lookup m x y else 0) (List.finRange 7)) (List.finRange 7)

def checkRow (m : Mode) (k : Kind) (i : Record k) : Bool :=
  let w := code k m.endOut i
  let demand := needs m (terminal w)
  (demand &&& covered m w) == demand

def LookupCorrect (m : Mode) := ∀ x y, lookup m x y = available m x y

def RowCorrect (m : Mode) (k : Kind) := ∀ i, checkRow m k i = true

theorem covered_sound {m : Mode} {w : ℕ} {b : Boundary} (cert : LookupCorrect m)
    (ok : (covered m w).testBit b.val = true) :
    ∃ x y : Colour, bit (chunk w x.val) y = true ∧ ∃ a, Coloured m b x y a := by
  obtain ⟨x,_,first⟩ := (bit_unite ..).1 ok
  obtain ⟨y,_,pair⟩ := (bit_unite ..).1 first
  by_cases used : bit (chunk w x.val) y = true
  · rw [ite_eq_left used,cert x y] at pair
    exact ⟨x,y,used,available_sound pair⟩
  · simp [used] at pair

theorem colour_from_checks {m : Mode} {k : Kind} {t : Colour} {R : Colour → Colour → Prop}
    (cert : LookupCorrect m) (rows : RowCorrect m k) (path : Realised k m.endOut t R)
    {b : Boundary} (ask : Request m t b) :
    ∃ x y, R x y ∧ ∃ a, Coloured m b x y a := by
  obtain ⟨i,port,fit⟩ := path.cover
  let w := code k m.endOut i
  have wants : (needs m (terminal w)).testBit b.val = true := by
    change (needs m (terminal (code k m.endOut i))).testBit b.val = true
    rw [port]
    exact request_bit ask
  have eq : needs m (terminal w) &&& covered m w = needs m (terminal w) := beq_iff_eq.1 (rows i)
  have test := congrArg (fun n : ℕ => n.testBit b.val) eq
  have yes : (covered m w).testBit b.val = true := by
    simpa only [Nat.testBit_and,wants,Bool.true_and] using test
  obtain ⟨x,y,xy,a,c⟩ := covered_sound cert yes
  exact ⟨x,y,fit x y xy,a,c⟩

end Seven.OppositeMarks
