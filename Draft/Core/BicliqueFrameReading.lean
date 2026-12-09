module

public import Draft.Core.GateFrameAttachment
public import Draft.Core.GateSymmetryAttachment
public import Draft.Core.GateG1Supply
public import Draft.Core.GateRowsData.BicliquePlacementIndex

@[expose] public section

/-! # Reading the screened placements of the two directed bicliques

For the first orientation some placements use a published row after a
permutation of its vertices and boundary slots. The remaining local
placements in both orientations use the three-star rectangle receipts.
-/

namespace Seven.GateSheet

open GateCore GateTable GateModeBits

namespace K33_0FrameTables

theorem named_local (full : G1FullRows)
    (frames : ∀ w ∈ codes, Covered GateBits.models[8]! w) :
    ∀ w ∈ codes ++ K33_0RenamedG1.codes, (packedStencil 8 w).NamedBank := by
  intro w member
  rcases List.mem_append.1 member with frame | renamed
  · exact (frames w frame).named
  · exact Reordered.named full (K33_0RenamedG1.complete w renamed)

/-- A named strategy on every surviving placement of the first orientation. -/
theorem named_screen (partner : G1Rows) (full : G1FullRows)
    (frames : ∀ w ∈ codes, Covered GateBits.models[8]! w) :
    ∀ w ∈ K33_0Screen.rows, (packedStencil 8 w).NamedBank :=
  partner.read screened (named_local full frames)

end K33_0FrameTables

namespace K33_1FrameTables

theorem named_local (frames : ∀ w ∈ codes, Covered GateBits.models[9]! w) :
    ∀ w ∈ codes, (packedStencil 9 w).NamedBank :=
  fun w member => (frames w member).named

/-- A named strategy on every surviving placement of the second orientation. -/
theorem named_screen (partner : G1Rows)
    (frames : ∀ w ∈ codes, Covered GateBits.models[9]! w) :
    ∀ w ∈ K33_1Screen.rows, (packedStencil 9 w).NamedBank :=
  partner.read screened (named_local frames)

end K33_1FrameTables

end Seven.GateSheet
