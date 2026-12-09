module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2086

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs030F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68f0069218361a, 0x675144e22c6a1a, 0x68eff6da18be09, 0x69f006da9d0a5e,
   0xce62cd9502185a0e, 0x6890b6a9b8bc1b, 0xbfddae7529f0a626, 0x671146da186e35,
   0x62edb53a14be2f, 0x64f0e632889a26, 0x68ea44e218be1a, 0x69b125018c5a15]

def area0 : Nat := 0x24891e2f5af57fef27fe255ef

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x688a73497c5226, 0x69ad55e9b8a615, 0x674ef4e214a61a, 0x670e76327cc62d,
   0x6710e3218c9a26]

def area1 : Nat := 0x27a3020000000029988c09800

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2086

namespace Seven.GateStar.Bank

theorem r015030211 : AllLabels ⟨0,1,5⟩ ⟨0,3,0⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs030F.fits Hubs211F.fits Hubs015N.sound Hubs030F.sound Hubs211F.sound false 2 Joint.F2086.selected Joint.F2086.complete

end Seven.GateStar.Bank
