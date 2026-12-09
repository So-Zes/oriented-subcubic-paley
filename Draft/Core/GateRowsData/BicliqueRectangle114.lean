module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs541FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F114

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs541F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x664f66a1909422, 0x67f01672551445, 0x691014a2308200, 0x68cf6749d8c022,
   0xbfd92953d1141803, 0x691077a3b0ee02, 0x6812c903217022, 0xca19893419c8c241,
   0x6913251a349211, 0x67f205e258c811, 0xbd9e2c85a9849208, 0x6510173a910400]

def area0 : Nat := 0x320c3081004bd8000008200001405e6c9d2022821a160cf0b1426539920f18994a44a914405b852a65a98424739d4af529

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xca9e8a7418d02206, 0xd19ac9b461141808, 0xd222ae14aa30640c, 0x690f9662908c00,
   0x68d0680ba52422, 0xcaa10dc5a9248a28, 0xd1decce341644405, 0xbfdc2a3499842201,
   0x6acf96624cb211, 0x61ac332144520c, 0x654df51a347611, 0x675206a21d064a]

def area1 : Nat := 0x24825b50611401442600196325b50083c09b42e58594b31011006ca10081203a20bd0f8808020080aa82328efae020a409

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x650f57a2ad040c, 0x6a30f672ed6645, 0x64cf96729cc221, 0x655016e2f0ce11,
   0x69d2a519a8c21a, 0xd19eca3451844402, 0xd1a36f4519d8280c, 0xc59b894231145428,
   0x5fae54aa20940c, 0x6a0f6359648222, 0x65d206a2b52445, 0x65efd542488214]

def area2 : Nat := 0x8860823609220851c800c88a282480b3a288073008008db0c000242160101000088024001210220981094054b0400b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x64d157a2307422, 0x65525602f0d418, 0x654f15e1a8c21f, 0x60ef476254ee3b,
   0x6a111631d09208, 0x650fd709d0a822, 0x690a346928220c, 0xca9e89d3e0802205,
   0xc3d9cb32c9146004, 0xcbe2ae13b9845015]

def area3 : Nat := 0x20080100a20a180000000000008008208020080080080880000a030000920000000002018020400920200cc220002081

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F114

namespace Seven.GateStar.Bank

theorem r001041541 : AllLabels ⟨0,0,1⟩ ⟨0,4,1⟩ ⟨5,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs041F.fits Hubs541F.fits Hubs001N.sound Hubs041F.sound Hubs541F.sound true 2 Joint.F114.selected Joint.F114.complete

end Seven.GateStar.Bank
