module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2798

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs333F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x622f23e168860a, 0xd065119712502810, 0xd4a36cd24918380a, 0x690fd789f07014,
   0xd51f2b94a1c41408, 0x67ed65c1c06221, 0x690f97128d185a, 0x61ee3521d4b407,
   0xd3e2ccd39170420a, 0x5f2cd571c0a230, 0x66506702a51431, 0x67f1573a6ce203]

def area0 : Nat := 0xd1a1e03f9b12ac78f568edaf

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a90d5c1c4a20a, 0x66520702a51814, 0x674e767a50f861, 0x67efd519707021,
   0xd222acd521185407, 0xd22029b4610c460e, 0xcda02e7521fc3815]

def area1 : Nat := 0x1ecb09bc00084000000024022

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2798

namespace Seven.GateStar.Bank

theorem r045333124 : AllLabels ⟨0,4,5⟩ ⟨3,3,3⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs333F.fits Hubs124F.fits Hubs045N.sound Hubs333F.sound Hubs124F.sound false 2 Joint.F2798.selected Joint.F2798.complete

end Seven.GateStar.Bank
