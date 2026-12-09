module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2584

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs343F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33a8b33cf255, 0x667246eae4f25c, 0x66708792388e32, 0x682cf401ecaa0a,
   0x690eb4e9908008, 0x5e4b9401588021, 0x62cf25dae4c816, 0x648ef679e48014,
   0x67525921e46427, 0x610cf5c9e49c1d, 0x62cf66b2e51c1e, 0x667244a1e48a20]

def area0 : Nat := 0x3141000906fffc000fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2584

namespace Seven.GateStar.Bank

theorem r035343151 : AllLabels ⟨0,3,5⟩ ⟨3,4,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs343F.fits Hubs151F.fits Hubs035N.sound Hubs343F.sound Hubs151F.sound false 2 Joint.F2584.selected Joint.F2584.complete

end Seven.GateStar.Bank
