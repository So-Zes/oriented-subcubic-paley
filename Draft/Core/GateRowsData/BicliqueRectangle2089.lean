module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2089

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs033F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17630c9210, 0x3256aaccf458, 0x5d8a53f1606220, 0x67aea6a2ecf45e,
   0x32e7a2ecf053, 0x17abd08218, 0x2ec491e82208, 0x336761e83008,
   0x2be411e86c10, 0x2f5619449208, 0x57ab33b9644a0c, 0x2a3499842008]

def area0 : Nat := 0x14ebd6ad58bd668d7fbebcfae

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x32e86acc6017, 0x6932e771e83211, 0x615057a1505622, 0x5eae93d1502e08]

def area1 : Nat := 0x5000000000018de840008027

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2089

namespace Seven.GateStar.Bank

theorem r015033111 : AllLabels ⟨0,1,5⟩ ⟨0,3,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs033F.fits Hubs111F.fits Hubs015N.sound Hubs033F.sound Hubs111F.sound false 2 Joint.F2089.selected Joint.F2089.complete

end Seven.GateStar.Bank
