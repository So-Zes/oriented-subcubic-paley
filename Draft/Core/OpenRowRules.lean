module

public import Draft.Core.OneOpenLetters

@[expose] public section

/-! # Finite statements used by the three-row path frontier -/

namespace Seven.OneOpen

open CleanWindow PathWord

abbrev State := Fin 791

def CoveredAt (code : State → ℕ) (t p : Bool) (U : Front) : Prop :=
  ∃ i, side (code i) = t ∧ (previous (code i) = true → p = true) ∧
    ∀ j x, bit (rowAt (code i) j) x = true → x ∈ U j

/-- Numerical checks on a family of three-row representatives. -/
class Tables (record : outParam (State → ℕ)) : Prop where
  start (t : Bool) (q : Fin 21) :
    ∃ i, check (record i) t false (startRows t q) = true
  step (i : State) (l : Letter) (allowed : previous (record i) = false ∨ pinned l = false) :
    ∃ k, check (record k) (!(side (record i))) (pinned l) (nextRows (record i) l) = true
  run_ends (i : State) (r : CleanWindow.Colour) (rq : bit (neighbourhood false 0) r = true) :
    large (collected (record i) (closing r)) = true
  shared_ends (i : State) (sg : side (record i) = false) :
    large (collected (record i) (fun j => neighbourhood true (arm j))) = true
  scale {t p : Bool} {U V : Front} (live : CoveredAt record t p U) (g : Slot)
    (carried : ∀ j, ∀ x ∈ U j, arm g*x ∈ V (j+g)) : CoveredAt record t p V
  shared_fork {t : Bool} {U V : Front} (left : CoveredAt record t false U) (right : CoveredAt record t false V)
    (y : CleanWindow.Colour) : ∃ x a, incident t y x ∧ x ∈ U a ∧ x ∈ V a
  run_fork {t : Bool} {U V : Front} (left : CoveredAt record t false U) (right : CoveredAt record (!t) false V)
    (r y : CleanWindow.Colour) (rq : paley r 0) :
    ∃ x a b, incident t y x ∧ x ∈ U a ∧ paley (arm a) (r-arm b) ∧ r-x ∈ V b

abbrev Tables.record {bank : State → ℕ} [Tables bank] (i : State) : ℕ := bank i

abbrev Covered {bank : State → ℕ} [Tables bank] := CoveredAt bank

end Seven.OneOpen
