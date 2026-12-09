module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2272

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x684d7411ac7a10, 0x64cad378d82a08, 0x6a6f56b9945410, 0x6992580bb0762e,
   0x1a0358c850200c05c02, 0xc65ae82359402004, 0xd21f8dd5da48d42a, 0x183b3d78872e0883008,
   0x691086e988ba2a, 0xc899ebc468c85017, 0xd01d2bc321005c18]

def area0 : Nat := 0x25ffb7fedef9ffcffb96bc7eb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2272

namespace Seven.GateStar.Bank

theorem r024000421 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs421F.fits Hubs024N.sound Hubs000F.sound Hubs421F.sound false 2 Joint.F2272.selected Joint.F2272.complete

end Seven.GateStar.Bank
