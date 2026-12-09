module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs330FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3375

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs330F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcb612de57a2cbc0c, 0xd09fee947a34940f, 0x1a8c5d5c772a108760b, 0xd56a8ff74a10940f,
   0x18527d2a8d2b85c1801, 0x1a4c5decf3250904404, 0xbb94e7b2b8e81802, 0xc1db2af3e910740b,
   0xd1d949e3b958520f, 0xcdddca937150841e, 0xd0a0f036723c9029, 0xd4279228c20c6a09]

def area0 : Nat := 0x35af063add9072c18d568d701

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd1dde7d3a1502204, 0xbfde6e13b9584401, 0xca642953e9cc880b, 0xcb644f3732710248,
   0xd01d0a7331201601, 0xce1fce36f2f1020f, 0xd418c7d2b8ac3c0f, 0xcb5fcef5e204900f,
   0xd1d8c9c3e95c2e0f, 0xd1dd2a14692c940b]

def area1 : Nat := 0x81044002580447a037009f

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3375

namespace Seven.GateStar.Bank

theorem r345330424 : AllLabels ⟨3,4,5⟩ ⟨3,3,0⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs330F.fits Hubs424F.fits Hubs345N.sound Hubs330F.sound Hubs424F.sound false 2 Joint.F3375.selected Joint.F3375.complete

end Seven.GateStar.Bank
