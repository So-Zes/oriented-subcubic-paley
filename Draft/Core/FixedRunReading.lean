module

public import Draft.Core.FixedRows
public import Draft.Core.OneOpenLetters

@[expose] public section

/-! # The inherited colour in a fixed suffix after a run opens -/

variable {represented : Bool → Seven.OneOpen.Front → Prop}

namespace Seven.OneOpen.Truncated

open Finset PathWord PathWord.FixedRows

def initial (U : Colours) (x : PathWord.Colour) : OneOpen.Front := fun j =>
  spread true (spread false (row true (arm j) ∩ U) ∩ row false x)

theorem initial_origin (U : Colours) (x : PathWord.Colour) (cs : List PathWord.Colour) :
    ∀ j, ∀ y ∈ (FixedRows.scan true (initial U x) cs).2 j,
      ∃ z ∈ U, y ∈ (FixedRows.scan true (initial {z} x) cs).2 j := by
  apply FixedRows.scan_origin (T:=fun z => initial {z} x) _ true cs
  intro j y hy
  obtain ⟨w,both,wy⟩ := mem_spread.1 hy
  obtain ⟨fromW,wx⟩ := mem_inter.1 both
  obtain ⟨z,pair,zw⟩ := mem_spread.1 fromW
  obtain ⟨za,hz⟩ := mem_inter.1 pair
  exact ⟨z,hz,mem_spread.2 ⟨w,mem_inter.2 ⟨mem_spread.2 ⟨z,mem_inter.2 ⟨za,mem_singleton_self z⟩,zw⟩,wx⟩,wy⟩⟩

/-- Finite extension condition for a fixed-letter suffix with six starting colours. -/
class EndRows (represented : outParam (Bool → OneOpen.Front → Prop)) : Prop where
  start {U : Colours} (six : 6 ≤ U.card) (x : PathWord.Colour) : represented true (initial U x)
  finish {t : Bool} {U : OneOpen.Front} (live : represented t U) (cs : List PathWord.Colour)
    {r : PathWord.Colour} (rq : paley r 0) (p : PathWord.Colour) :
    ∃ j v b, v ∈ (FixedRows.scan t U cs).2 j ∧ paley (arm j) b ∧ paley b r ∧ paley v b ∧ paley v p

theorem EndRows.terminal [EndRows represented] {U : Colours} (six : 6 ≤ U.card) (x : PathWord.Colour)
    (cs : List PathWord.Colour) {r : PathWord.Colour} (rq : paley r 0) (p : PathWord.Colour) :
    ∃ j v b, v ∈ (FixedRows.scan true (initial U x) cs).2 j ∧ paley (arm j) b ∧ paley b r ∧ paley v b ∧ paley v p :=
  EndRows.finish (EndRows.start six x) cs rq p

end Seven.OneOpen.Truncated
