module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1742

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs134F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66d156ca20600a, 0x3006a30cc649, 0x3368ab0cf459, 0x3366230cd451,
   0x69cfd59a8c6018, 0x62af46d26d1461, 0x69cff4da50a230, 0x68cdc519646018,
   0x30d6a24ca228, 0x336873d09a28, 0x3384da289a30, 0x315749a8621a]

def area0 : Nat := 0xd7ff5bf977f7fb5efe5fed26e5bf10ec2db14f219f41254ff1dfc7ff17ec7fb1ef85ff576c69316ec5ff15ec5ff43ec197

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66d1e72b2cce18, 0x33686bd13659, 0x32e8ab711461, 0x34e8ab0cc410,
   0x3156e1b8ba29, 0x5a8c461988a249, 0x69d4486b18d430, 0x3156a26c6230,
   0x34e632892451, 0x34692a8cdc26, 0x61cf46ca8cd228, 0x697154da28f861]

def area1 : Nat := 0x737dd3d77f45dc47f99ff55dd57d47fc53e238d42537dc1ce2fecf7c36f872f17fccf717ac56c00005fe0e7c86015aceff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1742

namespace Seven.GateStar.Bank

theorem r013134211 : AllLabels ⟨0,1,3⟩ ⟨1,3,4⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs134F.fits Hubs211F.fits Hubs013N.sound Hubs134F.sound Hubs211F.sound true 2 Joint.F1742.selected Joint.F1742.complete

end Seven.GateStar.Bank
