module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs541FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F302

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs541F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd19eca3451844402, 0x6550178b957811, 0xd1a36f4519d8280c, 0x68120749904410,
   0xca1507435984a822, 0x67f227d2e0640c, 0xc71e895419d83002, 0x67ebc468c82208,
   0x6a0f6359648222, 0xcb9d295469c49422, 0xd19dc9b248c4280c, 0x67ec85e2487a11]

def area0 : Nat := 0xc421181340c40104295080e29401142038a4420480300c00096a514936ae4e1570c18a1e2140136ac7c88220080320c000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x630e14d2486a10, 0x6a12883b98ee3b, 0x65501793c50645, 0xd19fae5571644211,
   0x680f6521687622, 0x6a111631d09208, 0x68cf15b914220c, 0x5ece9531b89422,
   0x6551e67304f845, 0x65ef853a310646, 0xbe54e922a0e04211, 0xbd9b2cc51a28440b]

def area1 : Nat := 0xa08c428042849b88225279caa28a0000402968a1050c20c12c40f401300e4030c225050000108100000004025050002503

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcea0aea619286e0c, 0xd4680fd74b5d5853, 0x6a73f8f3390601, 0x664f674a992422,
   0x69136772910632, 0x674ee4a0f44000, 0x690953d1d0c20c, 0xd51eadc541188a28,
   0xd5a6cf4641e8b222, 0xc55d8c4519dc440a, 0xca9e8e7519147421, 0x691224a9f0ec0c]

def area2 : Nat := 0x860d807661e50380442050001000a61d001800580e4200100c82748b00094094844000000c000000121140040028826088

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x644c85c128400c, 0x630d64aa08f40c, 0x680f6749704402, 0x65ee651a30920c,
   0x655025aa349211, 0x6acf65420ce245, 0x65116399501000, 0x5f2e64e9dc2000,
   0x644f432144300c, 0x622d94a1cc7422, 0x61cc85e2487a11, 0x68d0d7b351142d]

def area3 : Nat := 0x10014041d484001a4839420007c210400100240000200b00c94a10e9320c560090850a0a010c2000012094200880d00000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xcfe4abc409442202, 0xd1a7d1e7a0f42202, 0xd1df0f43a15c220c, 0xcda00dc4da0c8a3b,
   0xd1a6cfd4a248a849]

def area4 : Nat := 0x80054010000401080000000040000000000000000000024818000000300400000000000000000000000280081000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F302

namespace Seven.GateStar.Bank

theorem r001131541 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨5,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs541F.fits Hubs001N.sound Hubs131F.sound Hubs541F.sound true 2 Joint.F302.selected Joint.F302.complete

end Seven.GateStar.Bank
