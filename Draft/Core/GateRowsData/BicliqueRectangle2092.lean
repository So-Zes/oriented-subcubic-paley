module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs303FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2092

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs303F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2a4449704615, 0x316652750e64, 0x3016e9745423, 0x3486d21c5415,
   0x2dd5221cb812, 0x34f8b3213a84, 0x30b6421c9c0b, 0x2dd521545407,
   0x180a909c23, 0x180b58642a, 0x2dd5f9ac640f]

def area0 : Nat := 0x5df3ffe79fbffffbf7ffedef

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2092

namespace Seven.GateStar.Bank

theorem r015303111 : AllLabels ⟨0,1,5⟩ ⟨3,0,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs303F.fits Hubs111F.fits Hubs015N.sound Hubs303F.sound Hubs111F.sound false 2 Joint.F2092.selected Joint.F2092.complete

end Seven.GateStar.Bank
