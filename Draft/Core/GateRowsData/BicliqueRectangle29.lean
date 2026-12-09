module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F29

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5fadc559c86c30, 0x68cfd6728d0661, 0x68cf4559c85010, 0x68d1b80b711461,
   0x62aec4da28c415, 0x60adc5b9c8a228, 0x690fd6e1646028, 0x6ad467d3714630,
   0x5fae451a087e28, 0x68cfd519646005, 0x63ac451228c216, 0x3368abd0c654]

def area0 : Nat := 0x3fbaf3b3fee72b97ec14994ae43b07ac48b033650b5654bfe2fba39b2fac36b07cc14904a209f07ac08a03141080650bff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65505641a8c228, 0x6a8fd7228d1418, 0x68d1c7b3cd4e18, 0x635167b3711461,
   0xd2df6e2351445020, 0x30d7628d2451, 0x67d057eb918672, 0x66cc4592286000,
   0x68cfd659c88230, 0x65d236a2287230, 0x62ad74d9d0c42c, 0x68cfd519e85003]

def area1 : Nat := 0x45409488a228a04af4f313000b190a0000d5dc000082004412d44bf90e448212ae0c3130c4b9000444112dc401020d0cd

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x5467632990a228, 0xd3a1ad4652b12473, 0x6acfd721644018, 0x6ace451994c228,
   0x66cd26324d1418, 0x674fd5c1c8a230, 0x63ae6519885020, 0x62af4451886210,
   0x67afb5f9c4a228, 0x600dc50a28c207, 0x68ce6519e05007, 0xd1a18b5569b8d461]

def area2 : Nat := 0x91dc3310eb0d630180141892452f000292b0120292939c40551516501af044317c54500b2010d13581b455e02921331446

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F29

namespace Seven.GateStar.Bank

theorem r001014511 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs511F.fits Hubs001N.sound Hubs014F.sound Hubs511F.sound true 2 Joint.F29.selected Joint.F29.complete

end Seven.GateStar.Bank
