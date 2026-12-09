module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs115FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3321

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs033F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd120ede489783e0d, 0xc01e0c7589304a13, 0xd3284c75ba71062f, 0xd0a6b073497c3e1a,
   0xc01dcc55e1244413, 0xd10f0662c8fc560d, 0xb6d409142974a022, 0xd0e62c75eadc9841,
   0xd09a49c3c17c3e0d, 0xbc1d4b14f1e07e2f, 0xd124691430fc340d, 0xc4df8d2582185a0d]

def area0 : Nat := 0x5dbdc2451f262c18356ad593

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc01d4b045978260d, 0xcbdbca2459303e13, 0xcde5ef65da34fc1b, 0xd118ea246950220d,
   0xce1f8f043134260d, 0xd3a00c758a648a2b, 0xce64714782dcbc4c]

def area1 : Nat := 0x6b1a3803e004cb000000a

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3321

namespace Seven.GateStar.Bank

theorem r345033115 : AllLabels ⟨3,4,5⟩ ⟨0,3,3⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs033F.fits Hubs115F.fits Hubs345N.sound Hubs033F.sound Hubs115F.sound false 2 Joint.F3321.selected Joint.F3321.complete

end Seven.GateStar.Bank
