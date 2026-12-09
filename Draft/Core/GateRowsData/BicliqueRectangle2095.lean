module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs445FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2095

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs303F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xca9f0ea51259224c, 0xc51968d2b11c3813, 0xd0208f03c1348e0d, 0xcbe44d25a1e0b055,
   0xce9ece9329343a0d, 0xce5969542160ac2f, 0xcc213046dafcb022, 0x672bf501ec6e1f,
   0x68510752c4be13, 0x663095b1e0961f, 0xd1280db512242e0d, 0xd3208af3497c5c0d]

def area0 : Nat := 0x25cb10261efd63cdc9152d76f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69b398a3bcce0d, 0x6290b63a80ac13, 0x699046da85220d, 0x688d24899c9824,
   0x662d65e1e09a2f, 0x6611f76ac4b013, 0xb6d447e2f8bc380d]

def area1 : Nat := 0xfe2be00d0000721201480

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2095

namespace Seven.GateStar.Bank

theorem r015303445 : AllLabels ⟨0,1,5⟩ ⟨3,0,3⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs303F.fits Hubs445F.fits Hubs015N.sound Hubs303F.sound Hubs445F.sound false 2 Joint.F2095.selected Joint.F2095.complete

end Seven.GateStar.Bank
