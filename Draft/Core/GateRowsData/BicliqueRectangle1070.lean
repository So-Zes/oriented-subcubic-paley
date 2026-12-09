module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs141FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1070

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs110F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3518eab0e45c, 0x3488e9c8c832, 0x3568eb20e43b, 0x2dd6c21cb852,
   0x3568d3755839, 0x35672aacc802, 0x353729d0d402, 0x31a70a905019,
   0x348560e85618, 0x351809d06025, 0x31e723594832, 0x6a905459cc783b]

def area0 : Nat := 0xdefffdfff7fffffeffffffffd643ba9ffefff6fdf3fffffdfdffffdfff7fffffefffffffff6cbbebffefffeffebfffffdbc67f61bfe7ef9f7e6ffbfbe6cb827eab79bfeeac118823f9fdefffdfff7fffffeffffffff9643ba9ffffff6fde3fffffcad6ffe9ffe7efbf7efffbfbefcb82febb79bfeeac119ebbf9f9fffedffe7efff7effffffffef8afebb79baeabfdb9ebbfdf867d653ff7eebffe6efbffffdfc3febf7bfeeefdf3fb67f97

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3518d3951e74, 0x2e4521c86428, 0x3568eb207604, 0x30172358e45c,
   0x3518d3915687, 0x35687b50b839, 0x356722a50e5e, 0x31d6422d083b,
   0x3538eb918002, 0x35380b58601d, 0x2dd359685620, 0x34f8f2ac7204]

def area1 : Nat := 0xc0376cefe75dd6e257ddf7f7b78fe72c000e257a9c0000000d6bbfcffeffdffeeffdfffffffabe72800076f7ebffebaf89dd7fbdfff7ed9fff7fd9ffb7f74db60f144e777fdefe3fe87cd776df7f7ddd7ff5fddf7f7e7cae72b1446753fdc5817e87d43fb9ffefed9ffffffbffffc748b20c000fff7fbffe3fe87dd573dfffdcd97fbdffb7ff9c000b20f144fee7f755a1de87d6b7b8ffeaedab6ebfdaffebffa9b20c00054a6c297ebff8f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31c6f2ace45c]

def area2 : Nat := 0x12917a4dc0358440005005691000000000000000001213000000000000000000000000000000000000000000000000000012917a4dc035844000500569100000000000000000121300012917a4dc035844000500569100000000000000000121300012917a4dc0358440005005691000000000000000001213

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨1,1,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨1,1,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1070

namespace Seven.GateStar.Bank

theorem r005110141 : AllLabels ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs110F.fits Hubs141F.fits Hubs005N.sound Hubs110F.sound Hubs141F.sound true 1 Joint.F1070.selected Joint.F1070.complete

end Seven.GateStar.Bank
