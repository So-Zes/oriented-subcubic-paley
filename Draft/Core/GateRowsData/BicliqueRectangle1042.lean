module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1042

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs344F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3568cb88760f, 0x1a34753610, 0x3568e2bce001, 0x35671aa0ea5a,
   0x3197cb918664, 0x2ea699c8a223, 0x31d519380803, 0x31d551d8781e,
   0x3569b434c610, 0x35472aace20b, 0x1ab24d1451, 0x353722709023]

def area0 : Nat := 0x867da540003cff4107cfcbffded5a2fa79ff7ffdfeeb7fcff04302500003f3f184373fedfc7d4befffdf7ffbdbffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31564b0ce63b, 0x2e6712ad145c, 0x35456a047203, 0x3558d3813039,
   0x31e722a88805, 0x356a7320e439, 0x19b3f55620, 0x19b4646a1b,
   0x2d4489b4722a, 0x356439440602, 0x315759c4c006, 0x3568abcd4688]

def area1 : Nat := 0x928f3fd11847ff80247e3c7dd7ff1ff63bd8ae97f79f9f7ef108643d11509fea7b4def33d0dfcbffe12dbffefff1c56c69

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1042

namespace Seven.GateStar.Bank

theorem r004344144 : AllLabels ⟨0,0,4⟩ ⟨3,4,4⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs344F.fits Hubs144F.fits Hubs004N.sound Hubs344F.sound Hubs144F.sound true 1 Joint.F1042.selected Joint.F1042.complete

end Seven.GateStar.Bank
