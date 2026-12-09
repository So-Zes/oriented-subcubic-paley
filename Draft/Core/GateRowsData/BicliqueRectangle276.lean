module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F276

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc55e8dc451ac8a3b, 0x6670879190461c, 0xc95fad4642284401, 0x659246eae54880,
   0x611004aa148e22, 0x61c95371004404, 0x666f24aa288e22, 0x67eb245200c211,
   0x610dc5c184800c, 0x67f3a80b1d728d, 0xd198c85309186a11, 0x68efa772748e45]

def area0 : Nat := 0x9c2dd0d6428529bc2458f26885090429108b8ad5042208505b42d309b42858dfe2d79d1e205088002f8b0421691b429485

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ad2a71a8caa0c, 0x650fd6cb494e83, 0x68116749847c11, 0x6970b7a1b86e11,
   0x610eb642389c07, 0x6a8fa591dcd645, 0x667206e33d1422, 0x691245c274ce4a,
   0x66d00591503015, 0x68eee75a50d647, 0x5c8a7460d4300c, 0x65901792d4f240]

def area1 : Nat := 0xda2faca3f3efaa8c28708420984614060820c204000423e9a8827082f41dc006c2398b420c0001005000f00e082c61518b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xbf5b28c4518c6a22, 0x610c8591542a07, 0x691417d33d725c, 0x5aac746a006e1a,
   0x648dd59254dc45, 0x65f0875ac08e2f, 0x65f07592388e26, 0x6670775ac11c1b,
   0x654d9592891c0c, 0x61100631544415, 0x61ccf5e190220c, 0x65edc4ea0cc235]

def area2 : Nat := 0xd927d496d07741da35505de3794c4906401801158dd9040008205d053e4cc012a019840a08d9326000002201104200bc01

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x654fd748c8601a, 0x5d2c3371444011, 0x59e9538944601a, 0x5cea74b0f86a0c,
   0x62a9d3b9906414, 0x674ee6426cc821, 0x66d1664150640a]

def area3 : Nat := 0xac01b006400f00a800700020888006008000a00a020400000000110a242008a000098a0820108262800000002080000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F276

namespace Seven.GateStar.Bank

theorem r001131154 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs154F.fits Hubs001N.sound Hubs131F.sound Hubs154F.sound true 2 Joint.F276.selected Joint.F276.complete

end Seven.GateStar.Bank
