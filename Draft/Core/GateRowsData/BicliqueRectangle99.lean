module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs253FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F99

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs253F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x655186e2904620, 0x65ee1311388223, 0x3067a2b10e1f, 0x69d16491908a02,
   0x34892b21563d, 0x5ca9b230e02208, 0x3477fa48aa02, 0x318709ac8215,
   0x33c92ad4e63d, 0x31673a487e02, 0x3328d1e8b813, 0x30f76300e404]

def area0 : Nat := 0x37b80000003bfb0003efe5250a40a8e0210a7da29cfff1bef0000000594729b8407efbfddd0c2cc738e3d517efafddfd05

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69f2e8f3211a51, 0x2ff53a28f404, 0x34f87a48a202, 0x5fee14288c2810,
   0x62ae7701d8400c, 0x697466aab12a8d, 0x35680aece632, 0x33a7ea487a02,
   0x2e6572307410, 0x355739d07a20, 0x68ea72d8280200, 0x5468a3d0ec4416]

def area1 : Nat := 0x1805104802171c0000000cb3d3159e7b796fb3d0019e7f61f0000000c82792d8024328000361904a29299a68724c22dbfb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3516ead4b20d, 0x34d80b992a2d, 0x32a85a907a29, 0x3165418c8a26,
   0x32a8f300ec49, 0x34f469c87604, 0x2ee51a0c7a11, 0x2fd731dc8a0c,
   0x3468d3951a02, 0x31b709cc8c08, 0x68cf43b1240c04, 0x5d8a3438ec4411]

def area2 : Nat := 0x10000000000000000238326825b48c5008020020030200410820000004014c0e436087663a0801e0d90cb296eaf5436000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F99

namespace Seven.GateStar.Bank

theorem r001041253 : AllLabels ⟨0,0,1⟩ ⟨0,4,1⟩ ⟨2,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs041F.fits Hubs253F.fits Hubs001N.sound Hubs041F.sound Hubs253F.sound true 1 Joint.F99.selected Joint.F99.complete

end Seven.GateStar.Bank
