module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs244FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2972

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs333F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6acec6a28cd451, 0xd526d0d75aed0432, 0x69cf5660a04010, 0x68cfd451045415,
   0x69d256e24c4000, 0x69d488abd53661, 0x67d257ab517692, 0x69cf56e2484014,
   0x67d328abd14659, 0x34692a4d1441, 0x32682bd10428, 0x32e7a1888220]

def area0 : Nat := 0x548162858b1e2c58b360c58f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68d258ea4d1041, 0x61b057ab717692, 0x69d11491242808, 0x61aec4d2484210,
   0x668ec61924400a]

def area1 : Nat := 0x83000400004001002428000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2972

namespace Seven.GateStar.Bank

theorem r123333244 : AllLabels ⟨1,2,3⟩ ⟨3,3,3⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs333F.fits Hubs244F.fits Hubs123N.sound Hubs333F.sound Hubs244F.sound false 1 Joint.F2972.selected Joint.F2972.complete

end Seven.GateStar.Bank
