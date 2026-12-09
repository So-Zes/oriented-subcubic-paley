module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs304FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1354

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs304F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6908d439282208, 0xd0646b9348501c0b, 0x61ef674b308a2a, 0x654eb521e09a0a,
   0x602e96ea344410, 0x658f674a342e14, 0x69afa78a75064c, 0x66507772d4f077,
   0x65f225a9dca849, 0xc0e02db47160ac21, 0xd21eccf471382810, 0x690f2601e0a80a]

def area0 : Nat := 0x53540000a236cf410382ae1b8000c23904073df0080a216df042000014a934c02513ce59dc42246380000b512445dec096

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65f20883a4aa22, 0x6750d752d5224a, 0x6632058950500c, 0x66524772c0a824,
   0x6750b67259225a, 0x60ef0449e4b40c, 0x67f016da890e30, 0xc01d6e768a64f20e,
   0xc05d6953b900421c, 0x5f4e94a9285c21, 0x5b8ce4a244940d, 0x67af1581449413]

def area1 : Nat := 0xb38442010800000002ed1108042000000009004ad051c4ce030c0c300002cb20002ca512500002008820b29c8200212fba

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6510f752747e21, 0x5f2cd4aa38980a, 0x600f974a0c3611, 0xcf66724521344a0a,
   0xc59d699461141207, 0xce9f0ce471183a1c, 0xcadf8e760138320e, 0xd3de4803e1281409,
   0x61eee521e4b021, 0x6549646928480a, 0x60ec25c1e4940c, 0x602d24aa38b021]

def area2 : Nat := 0x242a6bf9082928042292cbefe422a4b08200422209b6fa1080412002800810d0000000843e106000010d04100008008104

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x665167530d1a4c, 0x5e29541928400c, 0x62cf15c9e0b00d, 0x65f23469a8b41f,
   0x654eb4a2448614, 0x666d65c170380d, 0x69b086ead5186b, 0x67f205c1406013,
   0xc89d8db509acb421]

def area3 : Nat := 0x240090084000000000000000000084000002400904231004000000100002902000000000000040302902021acd

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1354

namespace Seven.GateStar.Bank

theorem r011304124 : AllLabels ⟨0,1,1⟩ ⟨3,0,4⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs304F.fits Hubs124F.fits Hubs011N.sound Hubs304F.sound Hubs124F.sound false 2 Joint.F1354.selected Joint.F1354.complete

end Seven.GateStar.Bank
