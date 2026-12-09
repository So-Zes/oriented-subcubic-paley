module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F411

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbb1ce92391047220, 0x6a3056e2cd2428, 0x6a0fd7a28d0459, 0x68cd45a9e8b230,
   0x62adc4da287610, 0x68d2578bb12a1a, 0x68d036e28d288a, 0xcaa02fd5d9682006,
   0xbd9e2bc351446010, 0x66cf4462086a0c, 0x602ff738d44410, 0xd1a1cb853234923b]

def area0 : Nat := 0xd376539924e50ad6774c3d20e4bb530c00053d640300025bf0fb04ad0e703ca061a88b1f24421026ace30002f6b0fb0088

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5face639f08a02, 0xcbe2ace3c1388c28, 0x67cf651a48f829, 0x65d226a20cb220,
   0x58ca74198c8c18, 0x590b337168642d, 0x640dd519b8b220, 0xcd9b2c6491244205,
   0xd228d2578a541003, 0xbd52882389143015, 0xca9eccb51a28460a, 0xcf60ce263ad4d459]

def area1 : Nat := 0x400d224e76108445630aa40f10f040310dce7c000b08c00012c49a2184692ba4a4441b4a408a108492880256597de4001

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x58c9b3d1188222, 0x664fd7a1e8a228, 0x66d01581dcc214, 0x5e2bc419246402,
   0x655017818c9214, 0xd19ecdc4a8fc2a14, 0xd2a64c8439842611, 0xcca1ce46a2cd1a01,
   0x65d1a762ccc218, 0x6550d5e248b210, 0x69d0e5f254b42d, 0x69b0574af8f849]

def area2 : Nat := 0x2008000c02318f421b803c417009c024084200b10d00000002198f780a503b813149d23fac101040020a13983d80088960

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x691076e26ca80a, 0x65f15772911421, 0x60e9d49a307a22, 0x69d327b3d1667a,
   0x651157629d240a, 0x6a30e76190b42d, 0xcda4cc652248c821, 0xc053693319246414,
   0xd1a02d4351680801, 0xcfdd8be351848a01, 0xcca0af472acd0e40]

def area3 : Nat := 0x4650092125680a401e08300204020002c020000082467000016b0420000840000188030424000000800004000000090402

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F411

namespace Seven.GateStar.Bank

theorem r001143241 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs241F.fits Hubs001N.sound Hubs143F.sound Hubs241F.sound true 1 Joint.F411.selected Joint.F411.complete

end Seven.GateStar.Bank
