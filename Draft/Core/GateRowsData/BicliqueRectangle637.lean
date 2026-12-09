module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F637

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5fcd352a1cb81c, 0xcb100712e1385427, 0x68aef5322c3809, 0x69101791944a1c,
   0x686dd52a1c9e07, 0x68b01458d85612, 0x626dd68294c855, 0x602d7591ecc825,
   0x66f16792b4aa09, 0xc5d90a8339085c04, 0x68b026f1582407, 0x604a63d9783a0e]

def area0 : Nat := 0x20cf16fc48617fd49296fe49b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x622ed4fa3d0016, 0x690a43c8d8560e, 0x602ca521543207, 0x687387f3c9120e,
   0x66f176f1984822, 0x6a0fa6c2c8ac15, 0xc61e4d34b1e88e40]

def area1 : Nat := 0xd6910853f9000210d0000100

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F637

namespace Seven.GateStar.Bank

theorem r002040451 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs040F.fits Hubs451F.fits Hubs002N.sound Hubs040F.sound Hubs451F.sound true 1 Joint.F637.selected Joint.F637.complete

end Seven.GateStar.Bank
