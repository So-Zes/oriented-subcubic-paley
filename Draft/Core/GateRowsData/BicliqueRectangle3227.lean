module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3227

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd0649207026d308a, 0x66d1b722308c3e, 0xd5206dd438280600, 0x681368339cd453,
   0x6a91971b74c614, 0xcda53246e2e57038, 0x6a9086d21c6a0a, 0x6a9367b21c8c0a,
   0x654ed3e188600a, 0xcce36d4472309031, 0xc21d6e757240c451, 0x67ef13a9a86422]

def area0 : Nat := 0xef76108fbeff7c

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69106749f0c238, 0x69f207bb20f80a, 0x5e2e731914761a, 0x67ef675a310622,
   0x6ab155c2908c32, 0x667206aae0e44a, 0xd55d0c4591a88e46, 0xc0dd2c85e1f01402]

def area1 : Nat := 0x2008000348800006128a3

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3227

namespace Seven.GateStar.Bank

theorem r233334124 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs334F.fits Hubs124F.fits Hubs233N.sound Hubs334F.sound Hubs124F.sound false 0 Joint.F3227.selected Joint.F3227.complete

end Seven.GateStar.Bank
