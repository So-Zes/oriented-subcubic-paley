module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs244FSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3350

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs303F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcbe10d24812c440b, 0x19ec89a0782b088360f, 0xca5e0af4a9ec880c, 0xc1dd0b2479341e0c,
   0xccddab0349203c11, 0xbdd90b63d9145e12, 0xc5a28fc65288a82f, 0x1a6cc254ea5ba0c8409,
   0xcb212c75d2c0a80b, 0xcce28ed5a1a49411, 0xc1db689359a4a02f, 0xc9e00d15b2549022]

def area0 : Nat := 0x27b5366ffcf142d5c377ac583

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17734596b050224901f, 0xd061698421508811, 0xd32570079a349022, 0x189ba178b4481081809]

def area1 : Nat := 0x1e0000000020000d0030009

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3350

namespace Seven.GateStar.Bank

theorem r345303244 : AllLabels ⟨3,4,5⟩ ⟨3,0,3⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs303F.fits Hubs244F.fits Hubs345N.sound Hubs303F.sound Hubs244F.sound false 2 Joint.F3350.selected Joint.F3350.complete

end Seven.GateStar.Bank
