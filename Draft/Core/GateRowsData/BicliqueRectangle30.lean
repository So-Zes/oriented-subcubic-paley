module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs513FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F30

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs513F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1999c8aa2e, 0x1843c87c17, 0x355379400c03, 0x189b28ca29,
   0x17d370a027, 0x19635d142c, 0x1591d4aa2e, 0x184390f224,
   0x1aa4314c24, 0x31b6b9bc0c05, 0x19ac4d8204, 0x199aa5121c]

def area0 : Nat := 0xffff7df9fe45bfbfbedbbbfba39f14a4fefbfefdffbfe77bfbfee5ff9fefdff9fbedb36fbe18f94ac7ef9f6d9bbb7ee7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1889947c27, 0x1a54913c01, 0x1792c87217, 0x1a1395ae6f,
   0x19aca9f49e, 0x175ab91c36]

def area1 : Nat := 0x2453395a5d094121cc2b5ffd61772dc092102537f125809112d4298521509400106fc1004400425424013906fc0000091

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F30

namespace Seven.GateStar.Bank

theorem r001014513 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨5,1,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs513F.fits Hubs001N.sound Hubs014F.sound Hubs513F.sound true 2 Joint.F30.selected Joint.F30.complete

end Seven.GateStar.Bank
