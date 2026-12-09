module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F533

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs440F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e5520f06402, 0x3489d3913a71, 0x34864290f204, 0x1a8c05ba64,
   0x2da429cc7a2a, 0x3167a290c82e, 0x30172b70ec32, 0x18d321485c,
   0x348809904001, 0x3568c9ac5423, 0x30171b20ec18, 0x1ab43d6432]

def area0 : Nat := 0xb3ef95da18beff1043fff8279869b2fbefefffeb9ef7fbdbfb4ef14d800be7f3dc3ffffff9041fbffffeffffbdff7df77f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35272a90e432, 0x3488e390c83b, 0x34887b50783b, 0x32a8d9cc9c23,
   0x3188b2b89c02, 0x3518d375062d, 0x199c758064, 0x3358d439903b,
   0x301642a4ec39, 0x32f6c9d8b032]

def area1 : Nat := 0x88ad0491d06d63894c000fdfd641bd9665bc02d53cfdbf76180a5049200a7eda360200ffffce99ea2edec8235bdebbfc8f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F533

namespace Seven.GateStar.Bank

theorem r001440141 : AllLabels ⟨0,0,1⟩ ⟨4,4,0⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs440F.fits Hubs141F.fits Hubs001N.sound Hubs440F.sound Hubs141F.sound true 0 Joint.F533.selected Joint.F533.complete

end Seven.GateStar.Bank
