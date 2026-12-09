module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs413FSound
public import Draft.Core.GateRowsData.Hubs535FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1894

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs413F.chart Hubs535F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x319702443c0d, 0x354751f0e24c, 0x354381303e0f, 0x35586b815c58,
   0x3558cb895c71, 0x355751c4701f, 0x32381ab8ea1f, 0x3528dbe5327e,
   0x35298c6c7013, 0x319712443e06, 0x31c74380ea3e, 0x2ea550e0260b]

def area0 : Nat := 0xff2ffabbcabf8f3f16f8fdd2df833e3ff4d3e2ffefffaff0bef2ffabfee7f893f36fabdd2df89bea6fc93e2ffebffa7f8b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3559ec11c05f, 0x3548db8cea06, 0x3528e3ec7005, 0x32179b817478,
   0x35292accae13, 0x2ea55244b43c, 0x3558e2b88c3f, 0x3547c3815230,
   0x2f070a64f038]

def area1 : Nat := 0xfa440018636082c43c000f6d55aab8e78b3a224420fcfa083ba44001420a103920c800fe5e403220be03820c0008a4a103

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1894

namespace Seven.GateStar.Bank

theorem r013413535 : AllLabels ⟨0,1,3⟩ ⟨4,1,3⟩ ⟨5,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs413F.fits Hubs535F.fits Hubs013N.sound Hubs413F.sound Hubs535F.sound true 1 Joint.F1894.selected Joint.F1894.complete

end Seven.GateStar.Bank
