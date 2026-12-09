module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs355NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3381

def table : Masks.Tables := Masks.Tables.stored Hubs355N.chart Hubs303F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31680359402a, 0x54887421749c4c, 0x675145b9a4540e, 0x316693010e4a,
   0x3486eb00d613, 0x34fa243da45c, 0x34d521384c15, 0x3016b2fc5e23,
   0x34f80b69ac5c, 0x3416b2809c23, 0x67b14749005407, 0x3146b21cb80c]

def area0 : Nat := 0x6bf5bab6ffda9868910b548dbe5c7efaffffbfff3ffffdffff5343af3fafffffffffffffffbffdfffeffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x322823758069, 0x34f692f1625c, 0x3449d450d615, 0x33a8a1608a2a]

def area1 : Nat := 0x28d1980000003ffd7002e720003ff63002a00d1ff918fe28034ca9007ffe000350001df600d3fb11012a80

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,5,5⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨3,5,5⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3381

namespace Seven.GateStar.Bank

theorem r355303144 : AllLabels ⟨3,5,5⟩ ⟨3,0,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs355N.fits Hubs303F.fits Hubs144F.fits Hubs355N.sound Hubs303F.sound Hubs144F.sound false 1 Joint.F3381.selected Joint.F3381.complete

end Seven.GateStar.Bank
