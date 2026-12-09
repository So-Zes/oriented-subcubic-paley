module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs410FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1889

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs410F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9c715270, 0x1a939ce23e, 0x17630c9210, 0x3057a394b218,
   0x1aa46cec38, 0x19b3b18608, 0x1aac715c70, 0x1a72489220,
   0x2b33d1647630, 0x2e2619d47621, 0x1a91c47c21, 0x186a6d2420]

def area0 : Nat := 0xfeeffaf7eff78dfe6ffbfd22edbbdef7d2bfeeffbffefefabf6bff2dda7ff8b920c082d22f59f1a67d8bd66eeab5e7d7ae

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31c703282006, 0x19f4957638, 0x32e91c15e8bb, 0x171aa47814,
   0x18cb955c70, 0x1aab88ec49, 0x32e7a1e8ec28, 0x33d97495667a,
   0x35071aa4f028]

def area1 : Nat := 0xa0829230000182068bc43e48c1a2868b1a2b00f963c0869a3a083bb35697e119ee7dbffef75abd6fffbdb2eefb7ded69b5

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,1,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,1,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1889

namespace Seven.GateStar.Bank

theorem r013410111 : AllLabels ⟨0,1,3⟩ ⟨4,1,0⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs410F.fits Hubs111F.fits Hubs013N.sound Hubs410F.sound Hubs111F.sound true 1 Joint.F1889.selected Joint.F1889.complete

end Seven.GateStar.Bank
