module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F580

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd4204e3381645c0b, 0x68cfd7a1645c17, 0x64d056d35d1430, 0x604e853240a003,
   0x68ad34c1bc2e06, 0x66d15743691437, 0x622f0571944e13, 0x60aca4d1e86a28,
   0xcc622d4329485002, 0x64cd74d8f06c2c, 0x653026b93c5c05, 0x5f6a6369404803]

def area0 : Nat := 0xdb64000f76f4e9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5fadb450c45c0b, 0x6a8ff69ac4de57, 0x663196ba9cfa4f, 0x68f0479aa8da50,
   0x684c9549b46a17, 0x68afb742612017, 0x6530274260902e, 0x652fb532409024,
   0xc9a38f43a0d8501e, 0xd1a06ca350f03c17, 0xd1a26e5509ccde18, 0xc15b2ae368d85013]

def area1 : Nat := 0xb4980000888b16

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd1253023e9645c18]

def area2 : Nat := 0x10000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F580

namespace Seven.GateStar.Bank

theorem r002013514 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs514F.fits Hubs002N.sound Hubs013F.sound Hubs514F.sound false 2 Joint.F580.selected Joint.F580.complete

end Seven.GateStar.Bank
