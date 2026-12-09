module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3357

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs303F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5dea1420d84c07, 0xce99eb44715c2e11, 0xcd5d49e4217c4417, 0x602ca521e4aa36,
   0x666ed509e46c2e, 0x66aed5a238d217, 0x66b2457a24961b, 0x685084ea1ca047,
   0x68508791949624, 0x685097931d3c56, 0x666d659174aa17, 0x690f2521e4ca36]

def area0 : Nat := 0xd1b162911a2e344ad463cdef

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66aca611e4ac1c, 0x6611375b48962e, 0x6129e479348e24, 0x66afc792585e17,
   0x5f8ca591086417, 0x66b245a2911217, 0x666d76b2388e1c, 0x610eb471409c07,
   0x602ca521205424, 0xcb610ed481403815]

def area1 : Nat := 0xb80005ddd7110c9431000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3357

namespace Seven.GateStar.Bank

theorem r345303451 : AllLabels ⟨3,4,5⟩ ⟨3,0,3⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs303F.fits Hubs451F.fits Hubs345N.sound Hubs303F.sound Hubs451F.sound false 2 Joint.F3357.selected Joint.F3357.complete

end Seven.GateStar.Bank
