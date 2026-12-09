module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F223

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd1a32ae1e85c0801, 0xc622d0071b485e24, 0x5fad560a28a62e, 0x636fd70318d02e,
   0x698d7599846417, 0x66b1386b05143e, 0x6ab15571c0ca01, 0x62b0070371145d,
   0xd4e9b487131d84a0, 0x622f0510d84c00, 0x6849d449c45e06, 0x688743796c2c05]

def area0 : Nat := 0xb62de8f3e0e7891ebd5af7aae58f0ea272a5694f877e2c401ba214013c2a68b342dd8fc62e109aa285010000d861820e89

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x636fd6a228ce2e, 0x6a9457328cdc24, 0xd2d4073220d81a01, 0xc5220bf56a90e267,
   0x6ab463818c6817, 0x5fad7268c46003, 0x669198aaa94e65, 0x5b8a24da24c238,
   0x68d0c6a9b8c217, 0x69d358638d3c61, 0x68ef46e214ba04, 0x62cd26326d1261]

def area1 : Nat := 0x8daf14bb52cc22ba2c182a68a509f00e922b0aa20821029cbd665521e0a57b86e85f39baa65281c651a034a50017e253a1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd323d1c89b0d5467, 0x638fd6a298ce2e, 0x6889a329603600, 0x638d7409842e04,
   0x6a74d7eb506e2e, 0x62aae518ec4821, 0x66aac4521ca005, 0x65d1045190a02e,
   0x60adc64308de24, 0x66b218a2fd3c67]

def area2 : Nat := 0x1a05401201008400000002310040021048500000000000000e73b0da2e7a008cf7ab9eb27aa9a00010ce861a008a26a002

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F223

namespace Seven.GateStar.Bank

theorem r001113145 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs145F.fits Hubs001N.sound Hubs113F.sound Hubs145F.sound true 1 Joint.F223.selected Joint.F223.complete

end Seven.GateStar.Bank
