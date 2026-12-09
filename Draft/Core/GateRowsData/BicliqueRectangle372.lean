module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F372

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x690f2521e4ca36, 0xd51aeb247214480e, 0x602ca521e4aa36, 0x69f0f591e4802e,
   0x6910179328ca55, 0x6a7166bb3d4087, 0x6a313642e54c87, 0x674a8449acba1c,
   0x6ad166b268f255, 0x69f1052180aa04, 0x6751870a691265, 0x69516609d81a01]

def area0 : Nat := 0x16d8487947c46b74df2d712a0826047c0a8094800017fc4e717fcd2f967c08e74ff2573524826047058f0948907136c54b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc5950a43b0c84815, 0x6950172b04e640, 0x61ee2441006c2e, 0x690c9521745417,
   0x6691d79274f24e, 0x610c6379407423, 0x690d7642e4762e, 0xd221ec2521ccc801,
   0xc050a761a0b84800, 0xc05e4ca5321ca004, 0x65d1a89a58802e, 0x6731e6ea74a040]

def area1 : Nat := 0x81a507000409d116d452ad5f457004a2d7f108914f00000bd03190bc114050744245df430c529101911605a04ff41084b4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x5f8e5398d06417, 0x68b13791d87a24, 0x691346b954762e, 0xc61cae06d274ec4e,
   0xccdcaa42e96c2e07, 0x6751456a00de5c, 0x675117d320762e, 0x658e552220f22e,
   0x6a0d7641404817, 0x604e54f1ccaa17, 0x66ae6531e4762e, 0x666d749194a024]

def area2 : Nat := 0x15801da83700480005558529f0d9133000005255ef000000016f00d2010009e0254022012609243180bc125400005a0018

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5aeb2379246c2e, 0x623013c9d8a024, 0xcd230e565238c850]

def area3 : Nat := 0x201041040002000100040480004000824000000001080000000000104000200010004008000400000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F372

namespace Seven.GateStar.Bank

theorem r001140451 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs451F.fits Hubs001N.sound Hubs140F.sound Hubs451F.sound true 1 Joint.F372.selected Joint.F372.complete

end Seven.GateStar.Bank
