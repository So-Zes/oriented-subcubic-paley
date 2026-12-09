module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs445FSound
public import Draft.Core.GateRowsData.Hubs503FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2517

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs503F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb297e7e36098320e, 0xc8a08893693c2e0d, 0x66f0b7835cce0d, 0xb5d7e7b32970b047,
   0xd3689146db294c0d, 0xd093e863297c7e37, 0xc31d4661f8bc480e, 0xcae2ef7692fc4c1c,
   0x69b37889e06e2f, 0xd35deca4721cf050, 0xcf66e99431345e0e, 0xd3608652e8b01a09]

def area0 : Nat := 0x1f9e973c74bbd2cdbb7624d93

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x616ea4c934862f, 0xd1617005017c6c13, 0xb69a6bc589b45c13, 0xc09b6a240194be50,
   0xc2de0ea642fcce4d]

def area1 : Nat := 0x30d1a8010c04680000008c028

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨5,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨5,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2517

namespace Seven.GateStar.Bank

theorem r034503445 : AllLabels ⟨0,3,4⟩ ⟨5,0,3⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs503F.fits Hubs445F.fits Hubs034N.sound Hubs503F.sound Hubs445F.sound true 0 Joint.F2517.selected Joint.F2517.complete

end Seven.GateStar.Bank
