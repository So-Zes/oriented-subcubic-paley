module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs343FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2593

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs343F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x675246eae4d64e, 0x695164e990642c, 0x674dd439704220, 0x34f642751c4e,
   0x60cdd439702810, 0x34f642751c47, 0x610dd43970a20a, 0x6913a642749c2c,
   0x33a87bacd632, 0x3166b300c847]

def area0 : Nat := 0x1ffbbfbedcff77c7ab57ec5cb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2593

namespace Seven.GateStar.Bank

theorem r035343424 : AllLabels ⟨0,3,5⟩ ⟨3,4,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs343F.fits Hubs424F.fits Hubs035N.sound Hubs343F.sound Hubs424F.sound true 1 Joint.F2593.selected Joint.F2593.complete

end Seven.GateStar.Bank
