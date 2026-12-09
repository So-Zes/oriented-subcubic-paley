module

public import Draft.Core.OneOpenSlices

@[expose] public section

/-!
# Colour masks for the bit-sliced fork closure test

A single digit represents an entire right state. The nested bit unions
select a branch colour, a compatible open label on the left, and the
compatible open label on the right. In the run case the right labels
are reflected about the prescribed terminal label.
-/

namespace Seven.OneOpen

open CleanWindow

abbrev ForkKind := Fin 4

def target : ForkKind → Option Colour := ![none,some 3,some 5,some 6]

def other (k : ForkKind) (t : Bool) : Bool := if (target k).isSome then !t else t

def coord (k : ForkKind) (x : Colour) : Colour := (target k).elim x (fun r => r-x)

def linked (k : ForkKind) (a b : Slot) : Bool :=
  match target k with
  | none => a == b
  | some r => bit (neighbourhood true (arm a)) (r-arm b)

private def bits {α : Type*} (l : List α) (f : α → ℕ) : ℕ := l.foldr (fun x t => f x ||| t) 0

private theorem bit_bits {α : Type*} (l : List α) (f : α → ℕ) (n : ℕ) :
    (bits l f).testBit n = true ↔ ∃ a ∈ l, (f a).testBit n = true := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    change (f a ||| bits l f).testBit n = true ↔ _
    simp [Nat.testBit_or,ih]

private def result (w : ℕ) (k : ForkKind) (y : Colour) : ℕ :=
  bits (List.finRange 7) fun x => if bit (neighbourhood (side w) y) x then
    bits (List.finRange 3) fun a => if bit (rowAt w a) x then
      bits (List.finRange 3) fun b => if linked k a b then slice b (coord k x) else 0
    else 0 else 0

private theorem decode {w : ℕ} {k : ForkKind} {y : Colour} {j : Index}
    (hit : (result w k y).testBit j.val = true) : ∃ x a b, bit (neighbourhood (side w) y) x = true ∧
      bit (rowAt w a) x = true ∧ linked k a b = true ∧ bit (rowAt (record j) b) (coord k x) = true := by
  obtain ⟨x,_,atX⟩ := (bit_bits ..).1 hit
  by_cases yes : bit (neighbourhood (side w) y) x = true
  · rw [ite_eq_left yes] at atX
    obtain ⟨a,_,atA⟩ := (bit_bits ..).1 atX
    by_cases member : bit (rowAt w a) x = true
    · rw [ite_eq_left member] at atA
      obtain ⟨b,_,atB⟩ := (bit_bits ..).1 atA
      by_cases join : linked k a b = true
      · rw [ite_eq_left join,bit_slice] at atB
        exact ⟨x,a,b,yes,member,join,atB⟩
      · simp [join] at atB
    · simp [member] at atA
  · simp [yes] at atX

def forkCheck (i : Index) (k : ForkKind) (y : Colour) : Bool :=
  let w := record i
  let wanted := targets (other k (side w))
  previous w || ((result w k y &&& wanted) == wanted)

theorem fork_bits {i j : Index} {k : ForkKind} {y : Colour} (h : forkCheck i k y = true)
    (ready : previous (record i) = false) (type : side (record j) = other k (side (record i)))
    (unpinned : previous (record j) = false) : ∃ x a b, bit (neighbourhood (side (record i)) y) x = true ∧
      bit (rowAt (record i) a) x = true ∧ linked k a b = true ∧ bit (rowAt (record j) b) (coord k x) = true := by
  let wanted := targets (other k (side (record i)))
  have eq : result (record i) k y &&& wanted = wanted := by simpa [forkCheck,ready,wanted] using h
  have one : wanted.testBit j.val = true := (bit_targets ..).2 ⟨type,unpinned⟩
  have both := congrArg (fun v : ℕ => v.testBit j.val) eq
  apply decode
  simpa only [Nat.testBit_and,one,Bool.and_true] using both

end Seven.OneOpen
