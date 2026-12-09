module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs111NSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2864

def table : Masks.Tables := Masks.Tables.stored Hubs111N.chart Hubs003F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd1e53146da9cce5f, 0x6730e63afd0a5b, 0x69aff6ca80c660, 0xcc606bf5aabd0c4c,
   0xd2d4468230b4280b, 0xbfdf0e85f14c5a13, 0xce63cff6dae90c37, 0xcb6330263298f053,
   0xce6510e3396c7e0d, 0xd367b1263280dc2f, 0xd1200d24c1d89029, 0xd52230b5d288f834]

def area0 : Nat := 0x968b08f12084821e28582561c082000078a100718d8208000943758d343fd29da6c584162b29910073830000584341fd28

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xce222c65f2dca629, 0xd15bed553a14ea35, 0xcf65b124c9182813, 0x6970b6d9b86e2d,
   0xd4e8f2163a810c5f, 0xd1606f055298dc35, 0xd528b026aabcc658, 0xd121ca7489a4902d,
   0xd2e00c65ba44a63a, 0xce5f6db3f95c1a05, 0xc519a983e97c2603, 0xd1e63026dad5105b]

def area1 : Nat := 0x800010024a44930a2c2089e6b309382d611000000014aa082f8ae80b6b29c432c025ad2000806630800096b69090003f82

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xce25b00692fcce29, 0x68f0063af8c61b, 0x61cdb53218a62d, 0x672ff632889a1a,
   0x68f0e63a80ce5b, 0x61cd55f99cbe29, 0xce1fedf60a9ce063, 0xd11f0f35fabcf03d,
   0xc01a2c753220b64f, 0xcd21d024315c9a2c, 0xca5e6a04310c3e06, 0xc8e40c65b9f09844]

def area2 : Nat := 0xa20d51400007840a6810516584500610082ae2d886b00c501d6a2a3a44015e010288121288000460052c20088960020000

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x69b146caf90a37, 0x69b1163af8dc29, 0xcc639116ca9cc01e, 0xce222db5f1a43604,
   0xd15bea2429b48837, 0xc2d92a74d17c9027, 0xd1e00d55fa18a63a, 0xce200f0579a4d04c,
   0xce1d49c4c1e09a44, 0xcc618c75fad4ea5a]

def area3 : Nat := 0x8a2310408300080200800121800008200000003584021000890074016416d039c1c4010214744002800080040044213c01

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 392) hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,1⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,1,1⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2864

namespace Seven.GateStar.Bank

theorem r111003244 : AllLabels ⟨1,1,1⟩ ⟨0,0,3⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs111N.fits Hubs003F.fits Hubs244F.fits Hubs111N.sound Hubs003F.sound Hubs244F.sound false 2 Joint.F2864.selected Joint.F2864.complete

end Seven.GateStar.Bank
