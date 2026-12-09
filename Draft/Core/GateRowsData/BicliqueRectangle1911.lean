module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs443FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1911

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs443F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd4294dc4da28ba38, 0x622d13c0d85008, 0x68cfd6e28d1030, 0xc55a8c3389945801,
   0x68b0269a286018, 0xd3220d44d9c0500d, 0xd1a06f42c9184e17, 0xcda32ca4d9f8c451,
   0x68b0275304ea2c, 0xc55c6d74d9f4a234, 0xc9a330078b5c6830, 0x632d461264c41f]

def area0 : Nat := 0xcc58000000263b0001defd0f4cc00288430778d507994ff7f000088200001cf00004ff2b5c84202380d413fc804290c1ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcba06c146224c259, 0x698fb71268f02c, 0xcd22ad1431d4a043, 0xcda20e8431a06213,
   0xc0dd4e26fac51259, 0xbf5c4d2441645c0a, 0x68cf44d9f0d217, 0x66d0d621a8a227,
   0x6a9107c1a86213, 0x68b02531c0da17, 0x66cfd78b48b22e, 0x60ada61a28be46]

def area1 : Nat := 0x21c88d40000210020a03e21420dc8860000a69c82900002291040c79000306d14e7c6d10401194f7400016d4e79

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a91179b28ca0f, 0x68b02691d4b017, 0xcfa42ae531a4480d, 0xd161af0531bc4c25,
   0xd5646da4d9c0dc4d, 0x69d0d69acd3c30, 0x6a50d65b293658, 0x66d1c619e07e36,
   0x69d15782a4fc65, 0x68b025313c7024, 0x622e3491a06c0f, 0x68b3e89bccda38]

def area2 : Nat := 0x410400021c910909701ee2c0080404403450b1890b69cd0c10000000b1ae219037889242080042ae821cb3f8000402a001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68b10712602c08, 0x68b0479b64da17, 0x604e3531e09a2e, 0x5f0d151248a028,
   0x69d4579abcda17, 0x6890379ae8fa17, 0xcd9e69b351a0a03e, 0xd2a0ae76d2bd147a,
   0xc1a04dc3813c5024]

def area3 : Nat := 0x80000000000000200a516400080a800080680000028000c0042400001009000234b8001050004100000020928005001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1911

namespace Seven.GateStar.Bank

theorem r013443514 : AllLabels ⟨0,1,3⟩ ⟨4,4,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs443F.fits Hubs514F.fits Hubs013N.sound Hubs443F.sound Hubs514F.sound true 0 Joint.F1911.selected Joint.F1911.complete

end Seven.GateStar.Bank
