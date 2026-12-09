module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs121FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2084

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs030F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5bcdd5921cc007, 0x600eb699908e21, 0x6751263a208e1c, 0x348922e4f24e,
   0x682b93d9704607, 0x2fa75b00b807, 0x667085c29c9c2a, 0x341923594855,
   0x62cdf4e2386e07, 0x5d6c54b2008e0e, 0x62ecf531e4642c, 0x69ab23c970460e]

def area0 : Nat := 0x159bdb3d5d9ff6ff8b1c6edaf

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6670b7921c3815, 0x659164ea30c655, 0x674fa73b193a79]

def area1 : Nat := 0xf40302e00002007a00000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2084

namespace Seven.GateStar.Bank

theorem r015030121 : AllLabels ⟨0,1,5⟩ ⟨0,3,0⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs030F.fits Hubs121F.fits Hubs015N.sound Hubs030F.sound Hubs121F.sound false 2 Joint.F2084.selected Joint.F2084.complete

end Seven.GateStar.Bank
