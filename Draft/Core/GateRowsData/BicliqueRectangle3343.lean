module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs115FSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3343

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs303F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc01b6b73f12c2607, 0xcf628d0502450058, 0xcad7e963c1547e26, 0xd118ea246950220d,
   0xcc544912c0dc3e0b, 0xce5e0e8431589a0d, 0xcc658c7511f89812, 0xd1246ed430fc380d,
   0xce663235ba40fc1b, 0xce646d2581bc4c0d, 0xcf60ea0349405e1f, 0xced40913d990ac1d]

def area0 : Nat := 0x24e335be7dba42c7cb163c107

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc01e0c758a109813, 0xce628f05ba109840, 0xccde0862b9343e0d, 0xbcda4b23c17c3e13,
   0xcbe28d75b9343613, 0xce600ea58a34d64c, 0xd1208f233958440d]

def area1 : Nat := 0x3b3e7a000003e00010400048d

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3343

namespace Seven.GateStar.Bank

theorem r345303115 : AllLabels ⟨3,4,5⟩ ⟨3,0,3⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs303F.fits Hubs115F.fits Hubs345N.sound Hubs303F.sound Hubs115F.sound false 2 Joint.F3343.selected Joint.F3343.complete

end Seven.GateStar.Bank
