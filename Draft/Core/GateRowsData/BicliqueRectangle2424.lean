module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs413FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2424

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs413F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a73f5a830, 0x1a33711461, 0x2eb592389c40, 0x32c7926c1c07,
   0x2913c9446024, 0x19b4558662, 0x32a86a38500d, 0x33375b596432,
   0x196358f255, 0x1519a8a228, 0x34e9b1386013, 0x186b3d0040]

def area0 : Nat := 0xff2ed8b9e3bffbf728c85ffaed87fffffed7fbef0b7d6ffdb3f2efdb8e2bfdbbee2fbbbe6e7d0ffebd7f77fef3bdeecbfa

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34ba3434d451, 0x2d46430cd410, 0x186a8ca228, 0x195435468a,
   0x2d42a9305c18, 0x2c85ba8d146a, 0x3479b43588a3, 0x2c341954380e,
   0x2b24019c6430, 0x3237e990c251]

def area1 : Nat := 0xff3effe984c2088006b8ad05653b8a2b90f231aeb35f7faeeff7eff19845299864eb8ad05659bca6f19d731ee935f54e6b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2424

namespace Seven.GateStar.Bank

theorem r034413444 : AllLabels ⟨0,3,4⟩ ⟨4,1,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs413F.fits Hubs444F.fits Hubs034N.sound Hubs413F.sound Hubs444F.sound true 1 Joint.F2424.selected Joint.F2424.complete

end Seven.GateStar.Bank
