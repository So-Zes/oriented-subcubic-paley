module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1493

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs030F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x675174fa38da16, 0x68b327f2991619, 0x6691764a7d162c, 0x690de608cc4c0a,
   0xd0676fe52a88b823, 0x666a43c9b4c027, 0x622c952a20bc19, 0x6691664238aa07,
   0x69501331783614, 0x66edf609b09e25, 0x66f16531908e25, 0x69b0253294bc1c]

def area0 : Nat := 0x5cf376eddb3e3d1871e2d4ab

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x660d65b238a425, 0x686a64591c4e07, 0xd261ed8439701207]

def area1 : Nat := 0x1010000003820c580100700

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1493

namespace Seven.GateStar.Bank

theorem r012030451 : AllLabels ⟨0,1,2⟩ ⟨0,3,0⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs030F.fits Hubs451F.fits Hubs012N.sound Hubs030F.sound Hubs451F.sound false 2 Joint.F1493.selected Joint.F1493.complete

end Seven.GateStar.Bank
