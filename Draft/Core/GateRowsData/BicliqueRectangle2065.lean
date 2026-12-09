module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2065

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs000F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x65d25829e8c223, 0x66cf57626c9200, 0x64d157626d2400, 0x66cec619649220,
   0x5d89e471889210, 0x68cf455a289208, 0x66cf57a2247218, 0x67d2e92a282008,
   0xcaa36ad410d82210, 0xcba4b075ca911451, 0x60af45dacd1415, 0x5d89b321244008]

def area0 : Nat := 0x14891a055cfd600d0a8d3863a

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x626ec4911c6208, 0x64ccc552490430, 0x64ce9491244007, 0x64c822c8542002,
   0x67cec59ab13a10, 0x68d0d761c0ba08, 0x67cec619c4780e, 0x68315762a47010,
   0x69d25711c4921c, 0x61ae25da487807, 0x65ee159a48b20e, 0x65d07761e8741c]

def area1 : Nat := 0x100375ac05000240011a04380

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x60af4581d09207, 0x65d057a164a211, 0xcd62ac4611241007, 0xcd9fabb469e8540e]

def area2 : Nat := 0x2100000108000080800000001

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 98) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2065

namespace Seven.GateStar.Bank

theorem r015000244 : AllLabels ⟨0,1,5⟩ ⟨0,0,0⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs000F.fits Hubs244F.fits Hubs015N.sound Hubs000F.sound Hubs244F.sound false 2 Joint.F2065.selected Joint.F2065.complete

end Seven.GateStar.Bank
