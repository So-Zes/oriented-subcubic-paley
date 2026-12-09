module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs335FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3245

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs335F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x32e7036ce05f, 0x31d661e40600, 0x31d7232ce04c, 0x355721e02600,
   0x35675b20f213, 0x31b55244ec38, 0x35199c75667a, 0x2f875b911c47,
   0x354753955c70, 0x341759cc4008, 0x2db59a18e038, 0x353a0bd5c810]

def area0 : Nat := 0x481001d9e5c027e801f6e508a000000000000ffcf67a3fffb80a000000a203ed2d977ed1fb2f4dff3cbfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a7b90f207, 0x3558cb80983b, 0x3257011c5000, 0x30570218be38,
   0x324722a80e03, 0x3418cbb1c60e, 0x348a0c21d400, 0x333974756672,
   0x32b843810c47, 0x2f86dac91c38, 0x35679208aa03, 0x324702e4f21f]

def area1 : Nat := 0x20ca096a3000000000000000000000000000041b59add705000010c0420000329878a12ed1f7ab6defc968

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18ebc8c847, 0x35199ba9040e, 0x33375a64e05f, 0x33e8cb812414,
   0x2ea50208d410]

def area2 : Nat := 0x2000080007c01000000002c00000000000000000010000c800000000000005da002d802c011804618000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,5⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,5⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3245

namespace Seven.GateStar.Bank

theorem r233335414 : AllLabels ⟨2,3,3⟩ ⟨3,3,5⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs335F.fits Hubs414F.fits Hubs233N.sound Hubs335F.sound Hubs414F.sound false 0 Joint.F3245.selected Joint.F3245.complete

end Seven.GateStar.Bank
