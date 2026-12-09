module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F4

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x301711946003, 0x354a32a8e228, 0x2fd6b2a47406, 0x3568e3512206,
   0x2dc518f05003, 0x155a28c210, 0x2e455a28e661, 0x2fd721c86002,
   0x2bf35144340d, 0x316571887004, 0x3527d3705006, 0x2dc56a1c7c03]

def area0 : Nat := 0x77fcffe37fefeb3faddcb1fbc5bf37ec1cb776c53b37befff77fcfff37fefeb3fbddef17fc19737f45ff77fc57b37fefff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x15d9a8a218, 0x2c454a28ea3e, 0x2e23519c801a, 0x1a33b13618]

def area1 : Nat := 0xc29211a66b0004405328cc43000064900000b0000200030800003080041a88e8f39086e2bb18c00000000800000001

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F4

namespace Seven.GateStar.Bank

theorem r001014144 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs144F.fits Hubs001N.sound Hubs014F.sound Hubs144F.sound true 2 Joint.F4.selected Joint.F4.complete

end Seven.GateStar.Bank
