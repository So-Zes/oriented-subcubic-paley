module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs114FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F128

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18da8c7806, 0x1a32b8e205, 0x31c722a4ea08, 0x31c711c89203,
   0x1aabf5c403, 0x3528b1c47205, 0x18cb8ce061, 0x2ea5f9446028,
   0x1702a9143e, 0x30b6a2446018, 0x32c8db8d1439, 0x69b10519444410]

def area0 : Nat := 0xfefeed64793ff7bfabffdfffacfb7fbfff2fffffddfffffffde7eeff47bbdffaf3fffffffedff57bfdfafbfeffcfffffbf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3545dae4d403, 0x31b71184a005, 0x315791d4702a, 0x319591c09c18]

def area1 : Nat := 0x8028641000051b2522002984ef4990ca61b942a400900e58f000000008a03fb2da00000000968008009804a000008a03ef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F128

namespace Seven.GateStar.Bank

theorem r001044114 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs044F.fits Hubs114F.fits Hubs001N.sound Hubs044F.sound Hubs114F.sound true 1 Joint.F128.selected Joint.F128.complete

end Seven.GateStar.Bank
