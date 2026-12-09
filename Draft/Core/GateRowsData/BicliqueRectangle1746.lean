module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs135FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1746

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs135F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3558e3895aaa, 0x31972b80ea38, 0x354701d8e03e, 0x3528f4655c71,
   0x2e3702a90a3c, 0x3528da447828, 0x3538e3555271, 0x34e551c03e18,
   0x352489c47028, 0x1aac6d5c6a, 0x35486b80600d, 0x1aac6d5c6d]

def area0 : Nat := 0xeb7fafcebdb3b034efd3bb7e7abf1b7cbc99bfb75f8d3e74b2afd7ae46d1557e75efa3e7cfdebf1b35fed8589847a44000f3dc2c68d9405bd1ef32375abfe7fdfd1c76e00d00f26bcf9f9bf6e8ffff6febdfff7fddffadfebf3af6cec0d3af4efdf9eafc6df3f266fedd7a34f9d2cabf5ab91b6555f9d6becf9f3f7afc6cd7fb6162611e910003cf70b1a365016f479cc8dd6aff9ff7f471db803403c9af3e7e6fdba3fffdbfaf7efdff77f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31b571c4501f, 0x2e33b0f87827, 0x3528c37c7c38, 0x302549c0500f,
   0x69d107fb880602, 0x3558d9c4421b, 0x354a94387c28, 0x3546c9c47c38,
   0x3558f2b9467a, 0x34e892a8e270, 0x35486b89c09c, 0x18e3895c70]

def area1 : Nat := 0x7dfbefe0869e98f55bf58f4e40161a6ce5f10d33fefc91f28649dfaf7696980ffcfdc7fbb44657fbfcfbf60139d5a61708011c0078e302d201fffe801ac07fe3fffbd3a03db2f203de95499fb9f9fffbcfddbb007c01f7efbf821b7a63d56fd63d38005869b397c4b4cffff247ea19277ebdda69603ff3f71feed1195eeff3afc004e756985c20047001e38c0b4807fffa11eb01ff8fffeb4e80f6c3c80d3a15267ae7e7ff8f3f7fec01fa0

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x35492b891218, 0x3527624cf86a, 0x1a6b895075, 0x3548dc64701f,
   0x1812a8e003, 0x355712a49830, 0x354a91c4b005, 0x346829c47024,
   0x32668b2d8420, 0x32e86acc6017, 0x1a2c647005, 0x18a2a4ec3c]

def area2 : Nat := 0x7f71e773c03eed3cf95fe14e86993b7fc00201eb5f9f186560e7c9e6460b06fb46bdff0166274f5ff7a0dc00d8f00045000200fdf8402bc6edff7635599b8061c5b80a3b807067fc07802d16df8a90009bc346de0049f6c1010b34f1f8d10796307a1868c180147934346a34085c8bac004d1b0c0bcd00acc28f8bbbf138c927580000000000026003444048af19400858c0237eb00466e46868354007801e1efa00f4075f4d80000400000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1aab815206, 0x3528dab8a234, 0x2dc5528ce024, 0x350599dc7c2e,
   0x32e83381661b, 0x33692b99c018, 0x313803c15c59, 0x35551278f458,
   0x3449ac6de878, 0x3547028c4e0d]

def area3 : Nat := 0x197820a0152806200400464c0002864e010800054097008000000004600100e040000a2c80000000000000000000000000002a04b800000000000000000000000000000380000028b20003a38b800000ea000004edda7fbbb9a22ea60f1a766bd3b29fff8a6d44feffc1239e8d3cf2e14191226e04d18366ac57a3e442b114bf18186188044467d61d3c70207083004e8802e019680000402803400d10a1c9a7ffffae7fb80c290221017f

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,5⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,5⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1746

namespace Seven.GateStar.Bank

theorem r013135111 : AllLabels ⟨0,1,3⟩ ⟨1,3,5⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs135F.fits Hubs111F.fits Hubs013N.sound Hubs135F.sound Hubs111F.sound true 0 Joint.F1746.selected Joint.F1746.complete

end Seven.GateStar.Bank
