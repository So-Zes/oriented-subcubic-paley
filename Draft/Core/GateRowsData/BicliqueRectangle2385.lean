module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs350FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2385

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs350F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5fcd84f994942b, 0xd2e8f0e6c1945610, 0xc39feca5f1484a20, 0x62eda5e998660c,
   0xd2a2ec9361183208, 0x6870d5199cbc19, 0x697175e9988408, 0x662ff62a8d161a,
   0xd2d7ca7360d83208, 0xd0e26ef531b04019, 0xce5b0d74e1eca02b, 0x698fe6c294ee2b]

def area0 : Nat := 0x50bde024ab552c5eb152d58c

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x692c54f998ba11, 0x686fe611b0a819, 0x5feca5f198a425, 0x6871f539b08619,
   0x650fe6c2d06a2b, 0x660f95298ca425, 0xd167094379484a08, 0xbe5b0a64e1405620,
   0xd0dd8a736094320d]

def area1 : Nat := 0x12a4006e10002004040b88023

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2385

namespace Seven.GateStar.Bank

theorem r034350454 : AllLabels ⟨0,3,4⟩ ⟨3,5,0⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs350F.fits Hubs454F.fits Hubs034N.sound Hubs350F.sound Hubs454F.sound true 1 Joint.F2385.selected Joint.F2385.complete

end Seven.GateStar.Bank
