module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs144NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3189

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs303F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd3212db6bb083e1e, 0x64f1f68a85224a, 0x672f25b218960d, 0xd22791384bb53c42,
   0xcc65b096dad91e6f, 0xcc65af76ba249a36, 0xb455e91430742a12, 0x195c896250238dc440b,
   0x676eb4c23c4c09, 0xc1206da4b9a4ca50, 0xcb61edd50a38881d, 0x5f6d25a19cae0b]

def area0 : Nat := 0x14a646395ac108062c128142c56b95ac58b15a412a100e5eb806800214ac4300000000062875b12c8492812818a94cc012

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcae53227b35d5e7b, 0xbcd2a7d2c15c480f, 0x684f7752d91a44, 0x677087825cd237,
   0x6890b7bb412045, 0xcc606ca589a4964a, 0xce9eee844a04ca5f, 0xbd9aec73d9303c09,
   0xc7de0ba3212c3c1d, 0xc59baa14ea3cce09, 0xd05eeeb6db41025f, 0x684f76ead91e44]

def area1 : Nat := 0x188030000010024c900005c012400008724188012049014b0699000009a065210d00005a5a6fc7bd14b210d0210219

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69b27672890848, 0xd3684fc48a406c1d, 0xd0a82f65fa249444, 0xd35eed73f1301607,
   0xbbd2a91280dc240b, 0xca9d46f339583a0f, 0xca642dd6babcde64, 0xd3e5b0b50240b044,
   0x5f4ef6b2bcf642, 0x64f1f692c8ce58, 0x666f763ad8f04d, 0x69f144c1bc9012]

def area2 : Nat := 0x72c00000004a1008000000000c415900a0020841102015ff420631c10c2001000041210504109044082421e515906c105

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6791379ad8d637, 0x65aef4b958a00e, 0xb4596a1479746e17, 0xc05de9d4b9f48a42,
   0xcea4ef3522110656, 0xc9da2af409f49047, 0xc89ded74ca1c941d, 0xcb5f6e9642d11a4a,
   0xc9e3edd6ba84ce56, 0xd09eeed4c224a044, 0xc9dbaa437990be56, 0xcb620f0409dcaa44]

def area3 : Nat := 0x41000020000002000000200800984348000452001240180001288122703c08400140000009007401808412884a4

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 392) hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x307672c112502283c1609]

def area4 : Nat := 0x2400000000000000000002000000000000000000000000940000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.product (Masks.Product.column 392) hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3189

namespace Seven.GateStar.Bank

theorem r144303544 : AllLabels ⟨1,4,4⟩ ⟨3,0,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs303F.fits Hubs544F.fits Hubs144N.sound Hubs303F.sound Hubs544F.sound false 2 Joint.F3189.selected Joint.F3189.complete

end Seven.GateStar.Bank
