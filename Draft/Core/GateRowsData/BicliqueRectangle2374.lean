module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2374

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs344F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6950c79284f455, 0xcce1092281004e08, 0x698f4609e8a20e, 0xcd59eb2379842e10,
   0x69d0567a98ca49, 0x668fa6e1444807, 0x6951161b08d010, 0xc9594a33f1544007,
   0xbd14c99400d85824, 0x68b0269964602e, 0xc15b4a6449403212, 0xd3202f465308fc55]

def area0 : Nat := 0x84240820000eff00020984a542400820290c7fc884491c909886000000016590003f790000840c8a5000ccec00088ebe7d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x698fa6d341345d, 0x68b356d1e8be28, 0x62aeb61a98ca24, 0x658d44d2285c1c,
   0x66cda4d224c217, 0x66b005a2386c27, 0x610da591bcba0d, 0xd1996bb3c8d81c08,
   0xccdaed4471244e09, 0x66715451748016, 0x626b3339844e17, 0x669156d228ba2e]

def area1 : Nat := 0x48000000001a5b7d8002048010000005f4b7dc261900c000000852420000000170010000857431100003102403

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x622dc4da24ba24, 0x5f0da5322ca220, 0x695116a1a0a224, 0x69d147a2d08017,
   0xd0a4af0351306018, 0xd1a26ca5311c4809, 0xd15fa9e470d82e12, 0xcd604eb519945c1d,
   0xc55a8c234190b017, 0x610dc4da25002c, 0x66cda67ac8c227, 0x69d4c863253420]

def area2 : Nat := 0xa48c33800008020ba0820000433b4160000000000040285b85a64088000048800000000004000120

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6671384b4cca2e, 0x64cc7519f8a224, 0x67adc51224c210, 0x66d0d66280f036,
   0x689026b994822e, 0x668fa6d208c234, 0x68cfa65adc6217, 0x698c94d2088217,
   0x622cc611a08224, 0x68cf2611a8d017, 0x68cc9341545c17, 0x66cd04b208ba24]

def area3 : Nat := 0x21201040001104000008a0000104000100122010010000000840c04800028180004208000000000028000b300008e3e0c3

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x6670544a006c16, 0xca9f0eb521003017, 0xcadac9e401404808, 0xd36170561a006c24,
   0xbf1a8bb489606028, 0xcf9d4a13c1445018, 0xbc13668289084810, 0xd159ea64919c2e16,
   0xb513489309045017, 0xcd1b48a411445c18, 0xc45b8cc351746024, 0xcd9b89b449746018]

def area4 : Nat := 0x4084000200a00014010208000902c00011a542300080c5000000000400900000002be58000000200000004000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1a332d426c359482e07]

def area5 : Nat := 0x8000000000000000000004000000000000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2374

namespace Seven.GateStar.Bank

theorem r034344514 : AllLabels ⟨0,3,4⟩ ⟨3,4,4⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs344F.fits Hubs514F.fits Hubs034N.sound Hubs344F.sound Hubs514F.sound true 1 Joint.F2374.selected Joint.F2374.complete

end Seven.GateStar.Bank
