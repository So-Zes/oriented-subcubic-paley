module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs132FSound
public import Draft.Core.GateRowsData.Hubs450FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F311

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs132F.chart Hubs450F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1378d84806, 0x18e35cde50, 0x1531bc602e, 0x165b295e17,
   0x1651405c03, 0x16b9942e05, 0x1509bcba38, 0x1aa44d9424,
   0x189ab4de53, 0x19a3f06c2c, 0x19544d841a, 0x183b251217]

def area0 : Nat := 0x97eb938fef81dffffffdf7437dffffeeffbbffcffab7fbff3f7fefdafefdfffb5ffffff76f1ffb76eda5373ffffb77fbdffeebdfb7feedff357ef9f3e4f5ffbf6bfbf4f6bdfff7edd9bb7efdfab7ee59b7ecdf877e1e5dbf72f7af061d7ff5f7ddcf85bfffbbfeffdf3f7c78ffe3fdbfba2f7bf4f9ccfffebffff96f61bb32be5875ffeddffe7f38fff6d7ffbf7cf8f1e3cf87d6f7fa9debd7cb56bd5eb572edfbe7aedfb962c79b1e7cf8f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1569d85024, 0x1979a0ba24, 0x17e35d124d, 0x1650ec5c29,
   0x1a2250ec24, 0x16ba78a617, 0x1a2368682e, 0x1732a0c25d,
   0x13c1bc6c0f, 0x1729bc2e04]

def area1 : Nat := 0xfffefcffefd4cafffef8cc6f84cf1e6cfc31a69f0ffcfefce3f34ebd3affefaf7bc45d7fadd9fb77fcfbf62868d063478df7ed7ba7afd53d3275ebd7af6ffdbffeebffbefdfbc387dfb562c88b06015dabc2274e9d3868f1e351a41a2c48f1e001891e2c78f060c40b16284a3162c42f3e9dfbf1ead180568c5a316fc6a74e04f8b123c389162d5a304ad18b5644e9d2a64c1d429c027569800b4e115a3003c78f1a3c1001e000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F311

namespace Seven.GateStar.Bank

theorem r001132450 : AllLabels ⟨0,0,1⟩ ⟨1,3,2⟩ ⟨4,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs132F.fits Hubs450F.fits Hubs001N.sound Hubs132F.sound Hubs450F.sound true 2 Joint.F311.selected Joint.F311.complete

end Seven.GateStar.Bank
