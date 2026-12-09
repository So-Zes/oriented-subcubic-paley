module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs250FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F238

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs250F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3528db8d5271, 0x3548e1d47c06, 0x6aaa9389847828, 0x3528e3895c3e,
   0x3558db8c7805, 0x31b571c47c03, 0x2e35c1d4a63c, 0x308711843006,
   0x35270250e038, 0x3528caa8e205, 0x355712b8ea06, 0x32071354ea3e]

def area0 : Nat := 0xfefffbffefffffffffffffffc7d2beeffdbfefbfaffecffaffffffdffffffdfffffffffffeffbbfeffdbfefffaffecfdcf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3558db80e003, 0x31c719c07803, 0x3548cb80e238, 0x319712a8e038,
   0x31c712f81a05]

def area1 : Nat := 0xaf2df49ff2df48ff2ffcbae2bf490000000ff2c000ae2bb491413084c03270c1402208820308c00000000002080c430000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F238

namespace Seven.GateStar.Bank

theorem r001113250 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨2,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs250F.fits Hubs001N.sound Hubs113F.sound Hubs250F.sound true 1 Joint.F238.selected Joint.F238.complete

end Seven.GateStar.Bank
