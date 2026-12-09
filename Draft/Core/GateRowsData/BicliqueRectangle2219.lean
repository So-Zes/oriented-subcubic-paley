module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs334FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2219

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs334F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68d327e3a1102c, 0x69902532305c22, 0xd15ea9b3b13c5002, 0xc0976a1410ec2e11,
   0xd164afc72904480c, 0x68d0269a98a003, 0x5cee34c1a09e24, 0x5f6d346228682e,
   0x5d2d74d194862c, 0x652fb699fc9e2e, 0x67d1561a286228, 0x633066fa849027]

def area0 : Nat := 0xa8a0a20210effc0006ccbb6f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x684b555240c016, 0x67cfb699c09e2e, 0x684d7572406216, 0x68cef311085017,
   0x66cfb57994c024, 0x68d02712988218, 0xd19ea9b3b13c5004, 0xd0a7ccc531d85c22,
   0xd4a6ec9411842e03, 0xd15ccc2311682e10, 0xb5d5268280b04e03]

def area1 : Nat := 0x801200000104800097746d1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨3,3,4⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨3,3,4⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2219

namespace Seven.GateStar.Bank

theorem r023334514 : AllLabels ⟨0,2,3⟩ ⟨3,3,4⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs334F.fits Hubs514F.fits Hubs023N.sound Hubs334F.sound Hubs514F.sound false 1 Joint.F2219.selected Joint.F2219.complete

end Seven.GateStar.Bank
