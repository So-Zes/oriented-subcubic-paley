module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F571

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd4e3d026b998ae2b, 0xca5f8d8399485802, 0xd163cd3368d04002, 0xc09a6ad3413c1004,
   0xc09a4983e8ec5804, 0xc0e04e06993c4e0d, 0x1a23ecbe3b138783402, 0x684c9369042c02,
   0x64d0259998b22c, 0xbedcca1361484e04, 0xd41f69e4818cb216, 0xd4256fb6b9204e01]

def area0 : Nat := 0xa08cf3c940fff3de8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68b0272b4cb22e, 0x68b02691e8b22c, 0x684fb761d05804, 0x6531a532483408,
   0x68afb762b05a10, 0x6a3024c1245220, 0x604d359a28622c, 0x604d3598f4622c,
   0x592ac539b09e24, 0xc99f6d7480e82c10, 0xd15f6d9530b04e04]

def area1 : Nat := 0x132c0000020d257

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F571

namespace Seven.GateStar.Bank

theorem r002013421 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs421F.fits Hubs002N.sound Hubs013F.sound Hubs421F.sound false 2 Joint.F571.selected Joint.F571.complete

end Seven.GateStar.Bank
