module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2471

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34e8ab516e30, 0x336521a8c218, 0x2f85198ca228, 0x3488ab511430,
   0x34f8ab51868a, 0x3469b2183818, 0x3366e274d461, 0x2c747228c251,
   0x3458ab51868a, 0x3156e28cd24c, 0x2f85f9448e28, 0x2ca5199ca228]

def area0 : Nat := 0x9dfffbfdff47df177c5ff3ffe7fb5ffcfff1ffddff7ffcfef97ff5ffd6fc5df136e5fb57be5fb57fc5ff97ff5ffd7fe5ef

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x628a0471608240, 0x34e86b0c6223]

def area1 : Nat := 0x248000125c00000000000240494000008013d00840248000000000024dc000249c000000011524dc921208c0010404017

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2471

namespace Seven.GateStar.Bank

theorem r034443114 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs114F.fits Hubs034N.sound Hubs443F.sound Hubs114F.sound true 1 Joint.F2471.selected Joint.F2471.complete

end Seven.GateStar.Bank
