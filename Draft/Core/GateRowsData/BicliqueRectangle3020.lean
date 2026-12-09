module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3020

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs344F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69d057a3710431, 0x68d057626d2462, 0x66cfd763116649, 0xccdf0f2509e8e417,
   0xcb248e466278f050, 0x694fc79304f259, 0x666d759208922c, 0x67d2569a789e39,
   0x6833486ae4da36, 0xd1604d755200da61, 0x69910609a8b21c, 0x66b2e7d2cd2449]

def area0 : Nat := 0x800d11d90844110928128061a66b94e451144ac10c861f55f8c2c1870da44110a6812807281c406a84d30ee80858f2e493

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6850c7a304f255, 0x610ec591bc8216, 0x69d24652e5344f, 0x69cfc652dce44f,
   0x610df51988a224, 0x6ad34712a8da36, 0x66705609d4a024, 0xcd5f4f05c9bc8239,
   0xcce18f26ba240600, 0xd5aa4fa69ae53c50, 0xd19aacc55a84922c, 0xd45aeb3391bcc017]

def area1 : Nat := 0x107208a04500885104400a27d505022ac8a5104995200941910044202318daa25a4000000088612080011000c64163c000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd367b25351741a05, 0x67d137234d766d, 0x69d0567a98ca49, 0x68b0d652cd2440,
   0x666ec49a082e10, 0x6950871accde17, 0x6aafc519e4b22e, 0xd0626d74b208e458,
   0xd0622ec6ba18c24f, 0xcd926853d1804800, 0xcd246f0652ecda40, 0x69cdc49a08d410]

def area2 : Nat := 0x8738000822c000000200110000c20000000872a50784380208425241104000000009b622e16f926581b884a489e0000301

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6670866248a027, 0x65d027630d0036, 0x68cfc7624cf227, 0x6832488b4d8665,
   0x65905762cd3c49, 0x684cf531a8c249, 0x684df61224c417, 0x620a1441746224,
   0x5fad44999c7e2e, 0x69d1965279244f, 0x698ca4da00a840, 0x67d026bac50431]

def area3 : Nat := 0x900c424000000204108020a5000000003180000eb0180e4130244a4c0000c291104a69080000035840910900104170c899

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x66904762e4de50, 0xcce28d761a28e407, 0xd0622ec7135d7e58, 0xcf9b4bf5b9443e06,
   0xc55aeb154a44d241, 0xc8e16d45da242603, 0xbf5c6c1338dc2e01]

def area4 : Nat := 0x920024008400000002690920024000000000c0000000000000000000534105400014d00000000410001c000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3020

namespace Seven.GateStar.Bank

theorem r133344514 : AllLabels ⟨1,3,3⟩ ⟨3,4,4⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs344F.fits Hubs514F.fits Hubs133N.sound Hubs344F.sound Hubs514F.sound true 2 Joint.F3020.selected Joint.F3020.complete

end Seven.GateStar.Bank
