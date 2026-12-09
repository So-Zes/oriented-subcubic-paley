module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs055NSound
public import Draft.Core.GateRowsData.Hubs114FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2844

def table : Masks.Tables := Masks.Tables.stored Hubs055N.chart Hubs000F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x333672c8e230, 0x31c618e0400e, 0x333843888a28, 0x35570368e238,
   0x31b711c0ba38, 0x30d6a238701c, 0x1a7381543e, 0x68cd7350904018,
   0x34175af0ea51, 0x18e3855c72, 0x1702a4ea3e, 0x1aab91523a]

def area0 : Nat := 0x7fffbffcfbfbdfebffff7fdf7fefffffffffbff6f7fff77ffbffffffefbffdfdedfbf5dbd7fedffdfbedeb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1702a87c28, 0x3226a2e51c3e]

def area1 : Nat := 0x91a050081a000070a8032d0008990003800000158c0013580143e300fc0401bb6a8052340004dc002c00

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,5,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,5,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2844

namespace Seven.GateStar.Bank

theorem r055000114 : AllLabels ⟨0,5,5⟩ ⟨0,0,0⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs055N.fits Hubs000F.fits Hubs114F.fits Hubs055N.sound Hubs000F.sound Hubs114F.sound false 2 Joint.F2844.selected Joint.F2844.complete

end Seven.GateStar.Bank
