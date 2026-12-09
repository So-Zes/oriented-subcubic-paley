module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2782

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs030F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6710f4ea189a2d, 0x675126db00d229, 0xc2e00ed6da9d0c5f, 0x68ed54a1a4b629,
   0xc2a0cc763214dc5f, 0xd2e15006914c5e07, 0x69b0b6aafcdc53, 0x6770e511b89a26,
   0x6730b4e1706e27, 0x696ff6c1ac9a2f, 0xd11b6d25f1a43a1b, 0x69f1669270be1a]

def area0 : Nat := 0x379f5fed5ddda6e5eb5bafdbf

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68eff6da18be09, 0x691006da9d0a5c, 0xa9d388b3e1345e2d]

def area1 : Nat := 0x540000232e001800400400

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2782

namespace Seven.GateStar.Bank

theorem r045030211 : AllLabels ⟨0,4,5⟩ ⟨0,3,0⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs030F.fits Hubs211F.fits Hubs045N.sound Hubs030F.sound Hubs211F.sound false 2 Joint.F2782.selected Joint.F2782.complete

end Seven.GateStar.Bank
