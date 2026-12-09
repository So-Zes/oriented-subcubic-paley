module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F549

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a346380dc2e04, 0x6a4d2399bc3004, 0x632e2571d06c05, 0x6a11c712a51206,
   0x6891e4d194741a, 0x6aae1551947803, 0x634e34f1d47806, 0x6a91b651c47406,
   0x6a9116b9d05829, 0x688e56d228ec3c, 0x6a5186d2a47805, 0x68cd34317c7a17]

def area0 : Nat := 0x1611c410000fffc000f7f3f97

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x634e64d1d06c05, 0x68cad388f82e03, 0x6a6fd711d45c06, 0x63ce3518f04805,
   0x6a113538d84e1f, 0xc4e04d2568f45c0b]

def area1 : Nat := 0x882f468

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F549

namespace Seven.GateStar.Bank

theorem r002013145 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs145F.fits Hubs002N.sound Hubs013F.sound Hubs145F.sound false 2 Joint.F549.selected Joint.F549.complete

end Seven.GateStar.Bank
