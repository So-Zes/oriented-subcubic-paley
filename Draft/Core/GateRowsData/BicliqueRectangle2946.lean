module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs123NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2946

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs030F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x62ef25c9908033, 0x667085c2c91886, 0x6972467ae43a1c, 0x683245f200240e,
   0x683208a3ac420e, 0x6590f73ae16443, 0x3336b2c90e5c, 0x666974b1b8801c,
   0x672f24b1183816, 0x348791908015, 0x34867a911c55, 0x659165e9e4aa52]

def area0 : Nat := 0x158f173d1ebdf2c5cb962c5cb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65927843550007]

def area1 : Nat := 0x10480003400c0000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨0,3,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨0,3,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2946

namespace Seven.GateStar.Bank

theorem r123030121 : AllLabels ⟨1,2,3⟩ ⟨0,3,0⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs030F.fits Hubs121F.fits Hubs123N.sound Hubs030F.sound Hubs121F.sound false 1 Joint.F2946.selected Joint.F2946.complete

end Seven.GateStar.Bank
