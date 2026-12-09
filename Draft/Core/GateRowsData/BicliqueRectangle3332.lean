module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3332

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs033F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd1e62f0639304a11, 0xbc1789f3f18c3613, 0x1a03d94a913c1506211, 0xc1db6d958a18bc0c,
   0xcbe08de43214be22, 0xcd62aff6922cbc0c, 0x1953f1e077260b83611, 0xcae24ee2c130220d,
   0xd1e6cde4f1a4bc22, 0xcbe08de429a4bc22, 0xd1e0e9c43178200d, 0xd0a2f046a3391619]

def area0 : Nat := 0x278946ee5b9332c18a13fd783

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd2dec913f1287e0d, 0xbe138913c1504413, 0xd2e8cfe63af06c2b, 0xbf9bcb04597c2208,
   0xd11fed2489604417, 0xcaa08f063ac09811, 0x191b6562a0430fc3e0d, 0x19bbc1606e260ac2611]

def area1 : Nat := 0x6714000024c0040f140000e

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3332

namespace Seven.GateStar.Bank

theorem r345033424 : AllLabels ⟨3,4,5⟩ ⟨0,3,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs033F.fits Hubs424F.fits Hubs345N.sound Hubs033F.sound Hubs424F.sound false 2 Joint.F3332.selected Joint.F3332.complete

end Seven.GateStar.Bank
