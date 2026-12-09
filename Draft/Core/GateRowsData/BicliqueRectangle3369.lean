module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs244FSound
public import Draft.Core.GateRowsData.Hubs330FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3369

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs330F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcd624e957a34960c, 0xce206ed4f2349422, 0xcc244ca539dc8822, 0xce2451268120440f,
   0xd1e12ee5e2046c0c, 0xd2dfcf6702a08a0b, 0xce212ed579ecb60c, 0xd01feaf481d47629,
   0xc894a9c419086a24, 0x181bb5ca9c4692c440c, 0x1a3c1ddeb04a95c1201, 0xcb626e94e23c9411]

def area0 : Nat := 0x2ff7f6fd543172d4a7562df8b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd0d8ca73195c1801, 0xcddfeaf371287629, 0xcc1a0af44920441a, 0xc9ddeaf4aa10ae0b,
   0xcd5d0d14f23c9022]

def area1 : Nat := 0x800000ae000052a0000001

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3369

namespace Seven.GateStar.Bank

theorem r345330244 : AllLabels ⟨3,4,5⟩ ⟨3,3,0⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs330F.fits Hubs244F.fits Hubs345N.sound Hubs330F.sound Hubs244F.sound false 2 Joint.F3369.selected Joint.F3369.complete

end Seven.GateStar.Bank
