module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F237

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68cca519247208, 0x68cfd491c86c10, 0x60aec7230c4018, 0xc55eaec548782006,
   0x68ccb491dc920f, 0xcea42e6599e85a28, 0x5d882391046230, 0xcb9a8ba4c204ce61,
   0xd12068a419e8c224, 0x5d8d163a8cd451, 0xcf20a9d39964601a, 0x6ad268ab5d2418]

def area0 : Nat := 0x842a282142cc20982c5293fac18a34a56099a2c1e00208000f62d28a2529ff9982d5390ee80c231a161980211a2b00c9c8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65cfb6a244400c, 0x64d1581bc13a59, 0x685006318cb045, 0x66cf857a481808,
   0x60afd7a2911451, 0xd222aec519e06a34, 0xbf5e0d950a08e059, 0x67ac85d9848808,
   0x67d23452046410, 0x695466a2e92449, 0x66cf470a4d1408, 0xcba55144c2482002]

def area1 : Nat := 0x57010490402d8b06064000820001000008004020081c219cb068300930240000e88110920000812460820688410c6a0401

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x68cfd451040c03, 0x65d057a164a211, 0x69ac34c1a89210, 0x68cf43799c9208,
   0x5faf4579045014, 0x67cec61a008001, 0xc55d8d74c9183010, 0xcad368c281246020,
   0x61afb762fca208, 0x642ec60a8cd449, 0x6790c7ebb12451, 0x68d03661e8600a]

def area2 : Nat := 0x5440420400188211812fba0824210bcc0020083000400012939992420522400630124099018c0810090878090000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x588a3411245e0f, 0x68cf6693311c49, 0x61acf5da488004, 0x690fd5524cf441,
   0x68d05351246e11, 0x68cf34aa4c8208, 0x67d137630d2a71, 0xcaa4d194115c200e,
   0xbb14e622b8c8401c, 0xd1a3692429d0620f, 0xca60aec5019c401f, 0xce5f6c7599241a08]

def area3 : Nat := 0x90213602980062180a30a02896c2298a00a8a28420000154001084b0220088208000800240410000000000000800208802

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xcf5f4ea732484017, 0xcfa4a9e389645c11]

def area4 : Nat := 0x8000102200c0028000002000c000000000000000000008000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F237

namespace Seven.GateStar.Bank

theorem r001113244 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs244F.fits Hubs001N.sound Hubs113F.sound Hubs244F.sound true 1 Joint.F237.selected Joint.F237.complete

end Seven.GateStar.Bank
