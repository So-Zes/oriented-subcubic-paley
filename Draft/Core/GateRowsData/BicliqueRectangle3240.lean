module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3240

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x63508280d43208, 0x564ac3798c5610, 0x63efb4f9e4ec24, 0x66f2672a2cc017,
   0xcde4d1e72ad82e03, 0x6a3336bb184a20, 0x684ad491987a24, 0x66f2692ae8a417,
   0x67d216c27d2624, 0x677298b954762e, 0x63cdf50a08bc33, 0xd0a34c44fa40d047]

def area0 : Nat := 0x5cb16b45c7466599f26bc401

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5cc9f499d8ba24, 0x68afc76314e619, 0x5eed764304de50, 0x64d1e80bbd5850,
   0x6a7488d35d267b, 0x691456122c0e01, 0x6a34282b293e24, 0x677175d1706c2e,
   0x676f4449486407, 0x63cfc77ab0c850]

def area1 : Nat := 0x8822008c28900840010043aa

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3240

namespace Seven.GateStar.Bank

theorem r233334451 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs334F.fits Hubs451F.fits Hubs233N.sound Hubs334F.sound Hubs451F.sound true 2 Joint.F3240.selected Joint.F3240.complete

end Seven.GateStar.Bank
