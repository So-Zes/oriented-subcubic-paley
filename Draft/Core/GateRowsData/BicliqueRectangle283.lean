module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F283

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5f8c65120cf035, 0x60aec7230c4018, 0xd3a4afd641245a22, 0xd19e8dc499acb645,
   0xd3642d5561f0ce37, 0x68cfd451045415, 0x60ab3351247a29, 0x600ec491184210,
   0xbb12a6a288e46010, 0x5d882391046230, 0x620fd6a248ce20, 0x60ef57a1e85000]

def area0 : Nat := 0x90095ca54a8f6a0c295082f2918a34a0b4880280002008f6a142058620284031a2d10d0628c8b242040044351860029283

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68cf43d18c820c, 0x674bb49180a008, 0x65cf46a2ccf405, 0x68ccc519844615,
   0x5faec4a9c8a62d, 0x5faf463208b211, 0x598a33d1646a22, 0xd1a7cec619903411,
   0xcf234c75f9b8b437, 0xcbdb8b04c9645c01, 0xcba1ce5532482004, 0x5fadc51a085423]

def area1 : Nat := 0xc024001e10642198045213da604150840001004f282d80000a20d019a40d89844045902040100b00c0100000000b22e191

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6ad267ea491420, 0x5d8a1341389208, 0x5fac451a089205, 0x69d13491246e08,
   0xd4616f163ae8ce53, 0xd2e3d0b5f2446e11, 0xd1988ab2b8fc5808, 0xc75e6cb519884016,
   0xcd9faec4b248d249, 0x68cf4622ac2808, 0x54693462087218, 0x69cb3248e46008]

def area2 : Nat := 0x16b10406f804a008205a40eb164016907a800200803aa00808254000021008410400041214000021048412400040000c85

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5c8cc411889228, 0x684c9491ac9210, 0x65d10609646410, 0x654e4519b89229,
   0x68cfa6628cf430, 0x68cfd7a2588228, 0x658fd51a08b218, 0x67d2559a282e10,
   0x67d055d9844808, 0x65cc3419242004, 0x65d057a164a203, 0x60ab33d1a8b206]

def area3 : Nat := 0x8005091210440109443412e4004009000010f40001000400090210019824501980c71904000000c0350300035198000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x65d256e28c4001, 0x67d23813a51410, 0xcda4d01411506a30, 0xca986a6350803410,
   0xbf5ecd464248b251, 0xd1e00c63f1145e04, 0xd01aab8490f04006, 0xd19e8e455a14ba36,
   0xc7588a72e9404000, 0xcda36f5490f41000, 0xc05e8823d1047232]

def area4 : Nat := 0x8200012000400aa2a2020800000800a20a082080200000018028008000080000200020400008200810800280004402008

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F283

namespace Seven.GateStar.Bank

theorem r001131244 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs244F.fits Hubs001N.sound Hubs131F.sound Hubs244F.sound true 2 Joint.F283.selected Joint.F283.complete

end Seven.GateStar.Bank
