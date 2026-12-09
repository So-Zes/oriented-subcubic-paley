module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs335FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2993

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs335F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcce28ab468cc1c00, 0xce63ac5591280e00, 0xd0640d64b14c9a39, 0x6acdd5921c6607,
   0x6671d6e998b80e, 0x6932472268d640, 0x646cf4b2009240, 0x610dd592180e00,
   0x669046da592258, 0xd5a10e9501983800, 0xcea48e44a1e8b239, 0x33387bc96455]

def area0 : Nat := 0x59d074ed9dd0bc5000c2c00e

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x610993c9c8aa07, 0x6832466258d240, 0x65924692e50041, 0x662fa782690c4c,
   0x65911752c4f05f, 0x68cf24f9e4a60e, 0x6671d6dac8cc07, 0x69ef24a9c8721c,
   0x5f0dd501c8aa01, 0x683349233d704d, 0xca22cf45c9e8e439, 0xd05f2f472274e459]

def area1 : Nat := 0x2182000202020a352006f2

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcf64699371542008, 0xcb214be5ca00c639, 0xcea2cf04ca590c3c, 0xd4a56d64d209005e]

def area2 : Nat := 0x4000080000101

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,3,5⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,3,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2993

namespace Seven.GateStar.Bank

theorem r133335151 : AllLabels ⟨1,3,3⟩ ⟨3,3,5⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs335F.fits Hubs151F.fits Hubs133N.sound Hubs335F.sound Hubs151F.sound true 2 Joint.F2993.selected Joint.F2993.complete

end Seven.GateStar.Bank
