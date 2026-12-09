module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3318

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs030F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2d64397c9c1b, 0x344512746423, 0x68ea55008c340e, 0x3394e9384c15,
   0x689394ea383615, 0x34764270aa1b, 0x2dd431ac9c2f, 0x33a8a1ac541b,
   0x33a802306415, 0x687397f8b43815, 0x2cd5221c9c1b]

def area0 : Nat := 0x279f1ffddab3f3efefbf6cd9f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3318

namespace Seven.GateStar.Bank

theorem r345030144 : AllLabels ⟨3,4,5⟩ ⟨0,3,0⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs030F.fits Hubs144F.fits Hubs345N.sound Hubs030F.sound Hubs144F.sound false 2 Joint.F3318.selected Joint.F3318.complete

end Seven.GateStar.Bank
