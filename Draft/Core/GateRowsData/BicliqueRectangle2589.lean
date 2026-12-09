module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2589

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs343F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x62af4602188221, 0xce9faca601904220, 0x690dd5da6cc80a, 0x69edb4da08b20a,
   0x665206e3010e43, 0xd39ecf06e1b42808, 0x674fd66a349421, 0xc81e4dc51a1c8628,
   0xc3d9a90228c82c14, 0x665056ead53c32, 0x67eec4e9902e14, 0x600d45aa34860a]

def area0 : Nat := 0x2bea0000000fffc000afebfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcca40f25321c8616, 0xcca4095218bc4409, 0xcaa2abb43104640a, 0xcaa10b53e9908e0a]

def area1 : Nat := 0x1084000000000000005214000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2589

namespace Seven.GateStar.Bank

theorem r035343241 : AllLabels ⟨0,3,5⟩ ⟨3,4,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs343F.fits Hubs241F.fits Hubs035N.sound Hubs343F.sound Hubs241F.sound false 2 Joint.F2589.selected Joint.F2589.complete

end Seven.GateStar.Bank
