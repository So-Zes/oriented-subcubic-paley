module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1100

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs013F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨28,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x35471aa8e21a, 0x354893895c70, 0x2e671a8d1461, 0x31b6caa4ea3e,
   0x3558cb81383c, 0x31e8cb50a230, 0x19b370b628, 0x18a9c0c218,
   0x2ff711c47006, 0x3558e38d0a3e, 0x1a72f8c451, 0x1893518631]

def area0 : Nat := 0xfefffaffebfffbfeafffbfffffafffaffebfebfffffe7ffabfebffdffeaffbbff7ffaffffff9fb6affdbfeaffddfebc58b

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a7370c220]

def area1 : Nat := 0x60080000000000000180260080006009802000180200000000000000000000000018020001802

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨0,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨0,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1100

namespace Seven.GateStar.Bank

theorem r011013144 : AllLabels ⟨0,1,1⟩ ⟨0,1,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs013F.fits Hubs144F.fits Hubs011N.sound Hubs013F.sound Hubs144F.sound true 1 Joint.F1100.selected Joint.F1100.complete

end Seven.GateStar.Bank
