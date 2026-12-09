module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs103FSound
public import Draft.Core.GateRowsData.Hubs520FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1218

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs103F.chart Hubs520F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x35585b80e03c, 0x3548cb1d5471, 0x3528db8dbe70, 0x3528e388d21b,
   0x31b702a4e22f, 0x3528c9c4701b, 0x3546f9c47803, 0x35285b8cea3e,
   0x339873887805, 0x345501d45c29, 0x34d712b8e038, 0x31b702fce238]

def area0 : Nat := 0xfeeffcffebffbbff2ff9bfffffcffeaffdbde2ffcbfebffbbfeaf79bffeffdbffeffebff6ffcbffeffdbfeeffcbfeef79b

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨1,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨1,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1218

namespace Seven.GateStar.Bank

theorem r011103520 : AllLabels ⟨0,1,1⟩ ⟨1,0,3⟩ ⟨5,2,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs103F.fits Hubs520F.fits Hubs011N.sound Hubs103F.sound Hubs520F.sound true 0 Joint.F1218.selected Joint.F1218.complete

end Seven.GateStar.Bank
