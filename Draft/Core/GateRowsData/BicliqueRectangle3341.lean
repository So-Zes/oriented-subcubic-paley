module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs300FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3341

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs300F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33e8b9b08c09, 0x32d492289620, 0x2c349a10b20f, 0x2f476abc9209,
   0x3307abbcf810, 0x3095995c6008, 0x60ade421781208, 0x3256c27d1812,
   0x33773aeca41d, 0x3265a1ecb408, 0x56892221043009, 0x5e89b4b958401e]

def area0 : Nat := 0x1cdf7ffe7df3f2c58b764cd9b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33784b14f849, 0x303763711e08]

def area1 : Nat := 0x3300a201080000000c0034000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3341

namespace Seven.GateStar.Bank

theorem r345300441 : AllLabels ⟨3,4,5⟩ ⟨3,0,0⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs300F.fits Hubs441F.fits Hubs345N.sound Hubs300F.sound Hubs441F.sound false 2 Joint.F3341.selected Joint.F3341.complete

end Seven.GateStar.Bank
