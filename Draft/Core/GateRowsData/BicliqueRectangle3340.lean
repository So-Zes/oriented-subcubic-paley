module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs300FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3340

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs300F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33b92acc983f, 0x2f3249043e0d, 0x32e5da483e0d, 0x33e91abc7e08,
   0x326782dc920f, 0x33d81b2d7620, 0x2924115c260d, 0x3277a2dd3210,
   0x32d92adcfc10, 0x2f579acc9813, 0x3255bac4ac08, 0x31551a489208]

def area0 : Nat := 0x3def7ffdfcf3e6cd9f3ffdf9b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3340

namespace Seven.GateStar.Bank

theorem r345300414 : AllLabels ⟨3,4,5⟩ ⟨3,0,0⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs300F.fits Hubs414F.fits Hubs345N.sound Hubs300F.sound Hubs414F.sound false 2 Joint.F3340.selected Joint.F3340.complete

end Seven.GateStar.Bank
