module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F319

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs134F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc1d2a933c96c760a, 0xc8186ac51a1c940d, 0xc55aca34ca30380c, 0x602e96ea344410,
   0xd21ecf24d1181808, 0x674ce3e1906430, 0x68f004a238280f, 0x62ce74a8f05e17,
   0x688f95391c160a, 0xce5e2e9321445218, 0x66d0155a651854, 0x6912074aa8dc4a]

def area0 : Nat := 0x942c58b167cd8f14245df164e10c000018f000259b100c803163052904850ca063818212ec421042d0c206380001084499

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6750e78a550605, 0x690f65c0f05a1a, 0x5ece93e1144410, 0x650f9671e4b021,
   0x5cee454a0c8a0c, 0xd3506642e1145006, 0x59cc85e20cf45c, 0xcbdecf572b64aa21,
   0xc59ecf26a1682e04, 0x5f2e7582545e0a, 0x68d2b73aa94875, 0x640dd320f04411]

def area1 : Nat := 0x65092820a0008324c920a02040b000800036da8288430104108409a122c001125848f167049f1218495104449b061c000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x674ce5516c6a21, 0xca93a912d0a03004, 0xb899083321542806, 0x68d206a21c640d,
   0x690fd782286414, 0x667206aae0e44a, 0x67f08722e11a53, 0x650ff75a88421e,
   0x68d206a21cea0d, 0x6ab154a214ee14, 0x5f2f24a1e08a0a, 0x65707772a4d646]

def area2 : Nat := 0x22404b22628a429ff2c860210292163842a212000002504101ab92c002016e64b140800f800000000360022800002214e6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5fa95439286003, 0x6a4d64b1548c0c, 0x6591c461e49c11, 0x6ab347fb9d524e,
   0x65ef9672a90645, 0x697398b3c5484c, 0xc71e2a03a9943e02]

def area3 : Nat := 0x204005824409180050018020000800400040040000000088042111000011000000100062c100000100900001000000108

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F319

namespace Seven.GateStar.Bank

theorem r001134124 : AllLabels ⟨0,0,1⟩ ⟨1,3,4⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs134F.fits Hubs124F.fits Hubs001N.sound Hubs134F.sound Hubs124F.sound true 2 Joint.F319.selected Joint.F319.complete

end Seven.GateStar.Bank
