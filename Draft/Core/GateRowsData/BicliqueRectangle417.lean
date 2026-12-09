module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs150FSound
public import Draft.Core.GateRowsData.Hubs342FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F417

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs150F.chart Hubs342F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xaa8ec39, 0x1ab0e40a01, 0x18eb95c4ab, 0x1711cce43d,
   0x18e2b95672, 0xd51ca02, 0xaa87801, 0x1ab474ec71,
   0xd4a38a9, 0xc65ca06, 0x1ab2ac783b, 0xd455c72]

def area0 : Nat := 0x691805fcdd68bbf429dbb7dadebf9bfdfffefaefcf9d3974ffefd78b57bfffbb76edbbe3ff5ebfeedfffd7fcd8a72edfffd7fe7dfbe03fefbfbc1addfbd8b90bed1f5ffaeddb7eef9ab6bbccffffff8ba343c0015f29a7e117f37ffaefd0a76edf7b7afe6ff7ffffebbf3e74e7d3ffbf5e2d5ffffeeddbb6ef8ffd7affbb7fff5ff3629cbb7fff5ff9f7ef9dffbffef06b7fef62e42fb47d7febb76dfbbe6adaef33ffffffae9f0f0005ffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1721d4e800, 0x1ab5499c75, 0x18cc615600, 0xc795605,
   0x1aa4755465, 0x1ab399c072, 0x1721d47c39, 0x171aa89205,
   0xd4e3a06, 0x1722ac0c04, 0x18cbe0e01e, 0x172b8ce43e]

def area1 : Nat := 0x78728fe83fbf3f7687412f67dfbf234087fbe60b24903cffc46fd7d61a74f823f0c853b65fc91a2839f9d8fdf817c43f977c7c050146ef80009000d1801b1f17f803a3ee48750147c807afe8fae3f7e3436df74ff9fde1c6bfc0f56dfdd1938edd9f7ed0e9c13f4bd2209000fbe011bd5edd7bd3f48d83204a997f2456a557a407f6804a097e5db0000405032f4802d4ebf780047ddbf0284ffb2074e3bf601eb77af55fd00d0db78d3ce3f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18c9d4e41f, 0x18e3e9c6d1, 0xd55cca9, 0xd50e202,
   0xd4a363d, 0xd587004, 0xc6c7806, 0x18eab81003,
   0x18e38c7e32, 0x1aac70f06b, 0x1549f8c83e, 0x1aab899c73]

def area2 : Nat := 0xafd7f66bb5600075e912800000793f5af10253ad4f9ff8188cd94b8e4e15400b5eb357a38006ffc0b5850090015180000001fe756bc00d5ecffc7660ba327dfdb80058013d7ecdfe06809f4b4aff54141a1c95fd8600375ed9aed58000072448000029e46dffc4094eb4346fc00233652e393855000572c456df9019400000140240054e86000007f095ae00357b2f71c902e8c9b7b6e003e48401d935c81a0a7d097fed504128725ff2000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x154a58883e, 0x171300ea04, 0x1ab551ece2, 0x1aac6a1cce,
   0x183bd55c03, 0x1992dd5c03, 0x1238e03c06, 0x1248f03e06]

def area3 : Nat := 0xd18800040000206000000000000b0008d010008304000000004180000000000000000000034db0001480000000000000000000000000006b8c00021000346b000148100a580000000000cbc202340000000000000002b90b8022000001d800400000206cf023c440460038004000a0b10000080014c9cc00008009224000100000076001000002b93380021001240800000000d2bc000520405b2d20000000230b1c08f00014487b0010022

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F417

namespace Seven.GateStar.Bank

theorem r001150342 : AllLabels ⟨0,0,1⟩ ⟨1,5,0⟩ ⟨3,4,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs150F.fits Hubs342F.fits Hubs001N.sound Hubs150F.sound Hubs342F.sound true 1 Joint.F417.selected Joint.F417.complete

end Seven.GateStar.Bank
