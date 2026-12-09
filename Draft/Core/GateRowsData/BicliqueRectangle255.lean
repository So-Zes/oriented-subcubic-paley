module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs240FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F255

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs123F.chart Hubs240F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18b2d5225a, 0x18b41dce14, 0x1993c57030, 0x197b391845,
   0x195481c4b8, 0x1ab2908a21, 0x19d41dce83, 0x19fc18b428,
   0x1953c46422, 0x1943b9ccb0, 0x1aa28c8c21, 0x18b3c42202]

def area0 : Nat := 0xfeaf7cfd7af583f7ebd82de2e7e8bffd9b9f73d4bf7eef7199e293ae572d7cb46ad7cb5faddebd3ad4e95f2e5ca920254b7eadfbf76bdf83560558b468e5ebd72e54bd62b5cbd72d7ab9faa76f45265cf52fbee3dd6ffdf1f7d5dbf7fdfafde89f2bf63df8f5e39faf9e7cf8fbe7c797a63fedf3e3f72ffefffdfff7ff9fff7dfab14a95ad1cad68f3e7cf063a2ebd31f7ef9fa7df97b5dfedefdfbfffffffdd9f7e6df9e7e3c78e1e3870f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x183a510a73, 0x18b3c51a4a, 0x18ca510614, 0x199234e411,
   0x18b3396046, 0x1a5bc4f811, 0x17eb9d5414, 0x174a751a5a,
   0x16b230a83d, 0x183a50ee11, 0x19d4bd180a, 0x158190a821]

def area1 : Nat := 0xf3ebfdbdc650efffffdffffbef7bffffcbbf3ae551fffffdbfdfe7ffff7ffdaf4e7fdbffffd5a831b7cbefffffffffffffb4400ee33ff7feb53bffebdfdcb972e5c99738705189858e1f5ef9c2d6ef0e1ffe417eb2b51bb244558066fdfaf4efdfaf26c5fb97e4cfbf3e74e9d3a7d43d7e017af7e008af108d79f46e418b50010a74abc02f5e9c19d3ee4e0f3ee5cb830a0cb840e9d80568dd80000000000019bb264dd9366cc78f2a8c2bf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19d3a4f84a, 0x1833a50622, 0x17cb88ee14]

def area2 : Nat := 0xc000000c5810004188000000012205000628401162450910080000620480042018b122c5891200400000050b062c00314200000000000000000000000020000189160c00000000000004480100018810000000000002dd3a76e9dbb60c08096000090002880a34ed808402dcba36e000002acd1a72c05200029d396265cb000048000025009528000a2028d122000000000000960295ba16e980000000000025cb912e5ca964c180a2468d3

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F255

namespace Seven.GateStar.Bank

theorem r001123240 : AllLabels ⟨0,0,1⟩ ⟨1,2,3⟩ ⟨2,4,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs123F.fits Hubs240F.fits Hubs001N.sound Hubs123F.sound Hubs240F.sound true 1 Joint.F255.selected Joint.F255.complete

end Seven.GateStar.Bank
