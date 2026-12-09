module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs334FSound
public import Draft.Core.GateRowsData.Hubs523FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3056

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs334F.chart Hubs523F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2df569d8b22a, 0x3336eb008202, 0x3497ab595a6b, 0x34894469bca4,
   0x31a561a0b808, 0x3476f22cbc02, 0x3436b2e15a3a, 0x350852e4e83b,
   0x32c70af4ec3a, 0x3254e9d89201, 0x3488d374e833, 0x6a2fc6ea7c0200]

def area0 : Nat := 0x900c4c37fbe4835f3cfeb27a97cfffbcdeb5f3c9eab7aedebd4bd45175674bbc435d6be767dfbf7efdfbd4bfdfbd3ec422

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66d1e79370d84e, 0x3488d3d15841, 0x35187b84e86c, 0x3506f21c7a02,
   0x31e70a7ce85c, 0x31a70b61803a, 0x3518d3746820, 0x6ad056eb04cc02,
   0x6a10154194c859, 0x337853993833, 0x32686359503a, 0x349843b0b804]

def area1 : Nat := 0x46e55fd44b45281080000504552d14a042012a94b104a15f98e66dde23095701aee51d55cc8ca00015731aefdff5fee18b

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34f561d0a43a]

def area2 : Nat := 0x1a400001a4000000006901a400000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨3,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨3,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3056

namespace Seven.GateStar.Bank

theorem r134334523 : AllLabels ⟨1,3,4⟩ ⟨3,3,4⟩ ⟨5,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs334F.fits Hubs523F.fits Hubs134N.sound Hubs334F.sound Hubs523F.sound true 2 Joint.F3056.selected Joint.F3056.complete

end Seven.GateStar.Bank
