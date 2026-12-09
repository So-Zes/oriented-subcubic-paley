module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2907

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs333F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨392,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x355a3465e4a3, 0x3558e26ce062, 0x16e30d1410, 0x33a8dbd4a231,
   0x35593351889d, 0x3416a30d5238, 0x35271b70ea31, 0x32e8b30ce262,
   0x1a330cc441, 0x3246e30d143c, 0x35497228d415, 0x1ab24d1451]

def area0 : Nat := 0xbeff7f97f77fefffbfffffffd251f4dff7ffffc67dfffdfffffffcff7ffd7ffffffffffffd25175bf7efbffc417fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31c86b81726a, 0x351963f5c4c3, 0x186a08c200]

def area1 : Nat := 0x8692112c9940144c12372878a002495400000061720492000f9e700ca8638dea863ade80822196378000612308c000325c

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2907

namespace Seven.GateStar.Bank

theorem r114333144 : AllLabels ⟨1,1,4⟩ ⟨3,3,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs333F.fits Hubs144F.fits Hubs114N.sound Hubs333F.sound Hubs144F.sound false 1 Joint.F2907.selected Joint.F2907.complete

end Seven.GateStar.Bank
