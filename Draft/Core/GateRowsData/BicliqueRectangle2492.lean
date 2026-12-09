module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs443FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2492

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66d15619a8b236, 0x68cdc519a8b230, 0x69d156a26cf465, 0xcda2ada449846028,
   0xcd9b89b449746018, 0x68cc4451842e10, 0x5faf2619946228, 0x69d0d69acd3c30,
   0x62aeb61a98ca24, 0x66d256e3046228, 0x69cf87a1004017, 0x695155d988c218]

def area0 : Nat := 0x14800fa11cc187077e4bf90a45af867e987135acbb17fc5bf30bc1ff1dfc18e249e02f90a47fb8efe98f3dbefff37fcdff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x699156a26d1407, 0x66cc74da250461, 0x672f861a00a224, 0x62904539bca028,
   0xd1672eb5f2643e17, 0x6850178258aa2e, 0x62aca4da00b013, 0x64af2509e0a410,
   0x686eb4c9e8b217, 0x691317c35ca030, 0xd1a02ca3f0fc4807, 0x66d15611a8c21c]

def area1 : Nat := 0x134e71817ac008104012410dc40014b041d17f610111d0493461041043b840110044fc10dd4c152b0461136404911d3501

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x66d106e26ca20e, 0x656cf619e84810, 0x59ea3339408017, 0x5fad767a006e24,
   0x6950c79284f455, 0x6630875b312450, 0x620ea5da59040e, 0x66b15783596e65,
   0xc45b8c15b9e0ba3f]

def area2 : Nat := 0xc0208030002420000082306700009081000e26a8230342c2b0210000000000083e814806361aa04e0000a6248c702e8000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2492

namespace Seven.GateStar.Bank

theorem r034443514 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs514F.fits Hubs034N.sound Hubs443F.sound Hubs514F.sound true 1 Joint.F2492.selected Joint.F2492.complete

end Seven.GateStar.Bank
