module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs305FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1810

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs305F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x650e94a2488808, 0x64ab7519e89a24, 0x64ce9491243c10, 0x32e82bd176b3,
   0x67d037a2c0b20a, 0x65b077a2ecf421, 0x65d0579accfa2e, 0x2f5761a86020,
   0x5d893469241e08, 0x604d7499244014, 0x65cd9599e8b659, 0x64ca6469243c10]

def area0 : Nat := 0x1f9ed63c91b5db85ff97fe99f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34e6a2489208, 0x326491443010, 0x33e974156659, 0x5f2d14a2349220,
   0x65f25579e8b214, 0x5eaec49128400b]

def area1 : Nat := 0x33015bc84e78401d0001742

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,0,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,0,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1810

namespace Seven.GateStar.Bank

theorem r013305544 : AllLabels ⟨0,1,3⟩ ⟨3,0,5⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs305F.fits Hubs544F.fits Hubs013N.sound Hubs305F.sound Hubs544F.sound true 2 Joint.F1810.selected Joint.F1810.complete

end Seven.GateStar.Bank
