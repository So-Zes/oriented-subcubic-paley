module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs340FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F863

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs340F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18ac49e6e8529204a0f, 0xd0de8cd552406c29, 0xcde1298421503203, 0xd4a6efe682409622,
   0xcc1f6ee4f9084a05, 0xd466efe682409622, 0x687374e1a0ae19, 0x624f352a7c6825,
   0xbf1b0901b0c44809, 0xcaa069c4210c6c16, 0xb293485290e85a19, 0xc5dd0de4e1bccc2d]

def area0 : Nat := 0xc20b6fe108fef36bf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xce1fcde62a2cd82b, 0xd0df69c468f03c19, 0xcddf69f3b9605a02, 0xcde249045940661a,
   0xcddfc972a1483206, 0xce1fcc942a08560b, 0xcc62ee5329185a2c, 0xce22efe783245619]

def area1 : Nat := 0x494c000a10c944

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨3,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨3,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F863

namespace Seven.GateStar.Bank

theorem r002340151 : AllLabels ⟨0,0,2⟩ ⟨3,4,0⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs340F.fits Hubs151F.fits Hubs002N.sound Hubs340F.sound Hubs151F.sound false 2 Joint.F863.selected Joint.F863.complete

end Seven.GateStar.Bank
