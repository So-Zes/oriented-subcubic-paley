module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2895

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs000F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5ecdd6e2751445, 0xd4a83407131180bc, 0xd52670883ac0ee75, 0x6751675a38640e,
   0xcb248fd75b50e447, 0xd0236e067a54c236, 0x68cce43a0cc211, 0xd5266dd592ace232,
   0x65516672290e61, 0xd5680f257254ea51, 0x5fad6671e46422, 0xd01d6bc469dcea0e]

def area0 : Nat := 0x17e07bb067429f063859b1ffc08a026829a16dc17917fc5b316fc7ba1eec3de16fc7fb16a42921aec29f065010b15a000e

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xbc9909b41988c231, 0x65f0d84311644a, 0x680fd748c4440e, 0xd221eb955a38ea3e,
   0x69d33843a56062, 0x683245ca54a240, 0x654ae46950200c, 0x602fd6a1dc6422,
   0x644dd4a9449c28, 0x60efa61ac8aa07, 0x65f2a51a750654, 0xd06490774a248231]

def area1 : Nat := 0x152423018485681194449b7b44011024421002248a010012830c8dff90d6dfd973ac33b1eed0d8440432308c40000cc9f6

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd5267077735d5095, 0x65f168ab598677, 0x62ace5e190c415, 0x65f0f86b006222,
   0x5faf267a54ea22, 0x68322712f13c32, 0x6812289b217271, 0x610ee75a6d2c80,
   0xd221af2519d4b254]

def area2 : Nat := 0x7fa1a844a700c422a8cbe5f110d06181040208968008004017580b2027011484b80820410000100410480300880280577

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2895

namespace Seven.GateStar.Bank

theorem r114000154 : AllLabels ⟨1,1,4⟩ ⟨0,0,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs000F.fits Hubs154F.fits Hubs114N.sound Hubs000F.sound Hubs154F.sound false 2 Joint.F2895.selected Joint.F2895.complete

end Seven.GateStar.Bank
