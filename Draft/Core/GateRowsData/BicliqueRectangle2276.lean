module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2276

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66cf56a234a228, 0x68cdc61aad1461, 0x5c8d4519a8a228, 0x6a342a0b711461,
   0x62ac3310903802, 0x62ac44da287210, 0xd19ecd66a1546010, 0xc61d6c2519a83008,
   0xd328cd45411c6010, 0xd4220fd471445020, 0x2f5662286010, 0x3256a3306220]

def area0 : Nat := 0x244b0000000f3fc000ffeffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x54680399bca228, 0x66cdc582486218, 0x5eacc41184b228]

def area1 : Nat := 0x14b40840000fb00004014000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2276

namespace Seven.GateStar.Bank

theorem r024000511 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs511F.fits Hubs024N.sound Hubs000F.sound Hubs511F.sound false 1 Joint.F2276.selected Joint.F2276.complete

end Seven.GateStar.Bank
