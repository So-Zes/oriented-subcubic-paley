module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs330FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3366

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs330F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb8d529c46a2ca619, 0xd1dc0bc4f9985a06, 0xca624e2529284a0f, 0xce224d96aa14dc2b,
   0xd0ddaa94fa109011, 0xd325b1777b295a11, 0xd25f8f7731285c0f, 0xd4a70e96f1b87c2b,
   0xcde4285298f0441a, 0xd0d949c2b9084a19, 0xcc1b0b44294c8419, 0x6870a53a7c6a29]

def area0 : Nat := 0x259b351cd2e2e8cd8316ad783

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc49c4a5429d4560c, 0xd0e5f0a5529cc603, 0xd1e0ee05ea60cc48, 0xd5286f779af0cc09,
   0xce224fe6f22c561e, 0xc89d2a74592c5a12, 0xd1dbcbc47928521d, 0xd01feed469783409]

def area1 : Nat := 0x2600022008118210280200419

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3366

namespace Seven.GateStar.Bank

theorem r345330151 : AllLabels ⟨3,4,5⟩ ⟨3,3,0⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs330F.fits Hubs151F.fits Hubs345N.sound Hubs330F.sound Hubs151F.sound false 2 Joint.F3366.selected Joint.F3366.complete

end Seven.GateStar.Bank
