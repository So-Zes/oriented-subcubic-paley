module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs340FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F867

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs340F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbdde2b4331143e04, 0xca9fce56c20cb43d, 0x6a0e94da109421, 0x660f666ab08a28,
   0x64ccc3f9589430, 0x5f2e9421dcbc14, 0x6a3094aa0c8618, 0x6551a672d0fe30,
   0x65c953b18c9421, 0xca22ef0732d11e54, 0xd4e2ee7598e80802, 0xca1e2ac481d0a80c]

def area0 : Nat := 0x8044019a7c0007d9df7e

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5eacd469ec8228, 0x626ee4f9283c14, 0x5f2e7539b03402, 0x608f16f20cb40a,
   0x65f1273ab0e810, 0x670f77b338fa21, 0x62eef4aa148617, 0x650fc52a10a81a,
   0x68ec64a2348630, 0x670fe6ca7cb42d, 0xbdde89f3d10c5601, 0xca9b07f3a1505604]

def area1 : Nat := 0x801000000075840008262083

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨3,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨3,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F867

namespace Seven.GateStar.Bank

theorem r002340241 : AllLabels ⟨0,0,2⟩ ⟨3,4,0⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs340F.fits Hubs241F.fits Hubs002N.sound Hubs340F.sound Hubs241F.sound false 2 Joint.F867.selected Joint.F867.complete

end Seven.GateStar.Bank
