module

public import Draft.Core.PentSourceRows
public import Draft.Core.PentSinkRows
public import Draft.Core.HexSourceRows
public import Draft.Core.HexSinkRows
public import Draft.Core.HexLeafRows

@[expose] public section

/-!
# The colouring alternatives that exclude opposite arcs

A directed pentagon uses a path from a pure site to a sink. The main
hexagon uses a path from a sink. Its final case uses a path from the
other leaf, whose starting site may be mixed.
-/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

inductive Admissible : Mode → Kind → Prop where
  | pentSource (q r : Bool) : Admissible (.pent true q r) .source
  | pentSink (q r : Bool) : Admissible (.pent false q r) .sink
  | otherSource (q r : Bool) : Admissible (.v2 q r) .sink
  | bothIn : Admissible .v1InIn .sink
  | endOut : Admissible .v1InOut .sink
  | startOut : Admissible .v1OutIn .sink
  | pureLeaf : Admissible .leaf .source
  | mixedLeaf : Admissible .leaf .mixed

private theorem certified {m : Mode} {k : Kind} (h : Admissible m k) :
    LookupCorrect m ∧ RowCorrect m k := by
  cases h with
  | pentSource q r =>
    cases q <;> cases r
    · exact ⟨pentSourceInIn_local,pentSourceInIn_source⟩
    · exact ⟨pentSourceInOut_local,pentSourceInOut_source⟩
    · exact ⟨pentSourceOutIn_local,pentSourceOutIn_source⟩
    · exact ⟨pentSourceOutOut_local,pentSourceOutOut_source⟩
  | pentSink q r =>
    cases q <;> cases r
    · exact ⟨pentSinkInIn_local,pentSinkInIn_sink⟩
    · exact ⟨pentSinkInOut_local,pentSinkInOut_sink⟩
    · exact ⟨pentSinkOutIn_local,pentSinkOutIn_sink⟩
    · exact ⟨pentSinkOutOut_local,pentSinkOutOut_sink⟩
  | otherSource q r =>
    cases q <;> cases r
    · exact ⟨hexSourceInIn_local,hexSourceInIn_sink⟩
    · exact ⟨hexSourceInOut_local,hexSourceInOut_sink⟩
    · exact ⟨hexSourceOutIn_local,hexSourceOutIn_sink⟩
    · exact ⟨hexSourceOutOut_local,hexSourceOutOut_sink⟩
  | bothIn => exact ⟨hexSinkInIn_local,hexSinkInIn_sink⟩
  | endOut => exact ⟨hexSinkInOut_local,hexSinkInOut_sink⟩
  | startOut => exact ⟨hexSinkOutIn_local,hexSinkOutIn_sink⟩
  | pureLeaf => exact ⟨hexLeafOutOut_local,hexLeafOutOut_source⟩
  | mixedLeaf => exact ⟨hexLeafOutOut_local,hexLeafOutOut_mixed⟩

/-- The requested exterior labels extend over the cycle and its accompanying path. -/
theorem path_colours {m : Mode} {k : Kind} {t : Colour} {R : Colour → Colour → Prop}
    (types : Admissible m k) (path : Realised k m.endOut t R) {b : Boundary} (ask : Request m t b) :
    ∃ x y, R x y ∧ ∃ a, Coloured m b x y a :=
  colour_from_checks (certified types).1 (certified types).2 path ask

end Seven.OppositeMarks
