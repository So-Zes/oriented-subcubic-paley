module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3230

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x667086e2c9588e, 0x68324759881c02, 0x68cc9471cc8e07, 0xd3e42e45598c0e00,
   0xd21fef33911c7200, 0x6a333843ad6461, 0x682eb5f2041c00, 0x66f0f75a384007,
   0x64f0f68ae51c39, 0xd05d68c2811c0600, 0xd1648ef4b9e41c00, 0xd264897472048e42]

def area0 : Nat := 0xacfc000dd7ebee

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd05eeeb682f48e44, 0x682eb419046407, 0x602eb52230c447, 0x690ff773ad1c00,
   0x682f35c98c2007, 0x69745843c8f255, 0xd062ac65c9c80e00, 0xcddba8e2d0e40e01,
   0xc9e14eb68ae51c84, 0xd3e7ef77926cf210]

def area1 : Nat := 0x53a00002681615

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3230

namespace Seven.GateStar.Bank

theorem r233334151 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs334F.fits Hubs151F.fits Hubs233N.sound Hubs334F.sound Hubs151F.sound false 0 Joint.F3230.selected Joint.F3230.complete

end Seven.GateStar.Bank
