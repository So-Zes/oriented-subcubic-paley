module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F928

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs044F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1aac6da6ae, 0x18e388ea03, 0x18db915275, 0x1a91c47c05,
   0x18cb8ce806, 0x1a938d523c, 0x18eb90e44c, 0x35571b895403,
   0x1aab98e203, 0x1a7c3d8041, 0x1ab46dc801, 0x1a9479c0a9]

def area0 : Nat := 0x8a2bdd7373fff7ce6effdffffbdb7fd7ff6ffffffffffff9f8a2bdd7331fff7deefffdfffbedb7fd7ff6ffffffcfffbf9f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19d3750e5c, 0x18e38c6410, 0x31971a28c405, 0x170aa87c05,
   0x1aa1d47403, 0x34e9b4715275, 0x29e3a9843815]

def area1 : Nat := 0xb2e69cf15aa1bc21834a7827bd4a969e8fe72e218e34aa068b8ee9cf06b2bf9298089e1b46fcfafe4cf030e298dbfae069

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F928

namespace Seven.GateStar.Bank

theorem r004044111 : AllLabels ⟨0,0,4⟩ ⟨0,4,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs044F.fits Hubs111F.fits Hubs004N.sound Hubs044F.sound Hubs111F.sound true 1 Joint.F928.selected Joint.F928.complete

end Seven.GateStar.Bank
