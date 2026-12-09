module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs151FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F136

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd2202b8501003013, 0x690d6642386418, 0x6731467a1cb801, 0xc05e0e765a58fc55,
   0x674dd6bae50061, 0xc21c4dd4b0902e02, 0x690fd6b2691c1c, 0x62ce76d290f20b,
   0x674eb4e8c45e06, 0x68eab321605e0e, 0x69f0179260aa01, 0xd2e2cf2549c45213]

def area0 : Nat := 0x8025050000af2980231cfc1350500ca2019c33d145e12ef09a314000108649b00025b523c8020b6c8898b7f40b4330e5b9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66723639e48030, 0x6690175a8c9c07, 0x69efd6eac85a13, 0x691198b3ad448e,
   0xd21f4f24e9801a01, 0xc59d699230a82005, 0x68d086021c340d, 0x68f2c6b1acc654,
   0x61708722f90e0d, 0x674c03c9543e13, 0x62ccb521e4b030, 0x348521acaa0e]

def area1 : Nat := 0x90c000000004b6000049436dc04012f84941274da6365a5310001204421824008008081ef528626c03984b283ad0ed1240

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x666f24e9e48010, 0x62ccf591e4aa08, 0x65908552388e11, 0x69724762588022,
   0x659076cac8f455, 0x6750f591545228, 0x6590175940922a, 0xc4dd4be26128521a,
   0xd1df2a74a1ac8e02, 0x301792909c07, 0x6890862264aa07, 0x5dca74b1ac9c35]

def area2 : Nat := 0x328988400014640040a08084503402896142ca0c830ac14e780010004310820832c24ac1210c42ba20408b2d040c028000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x648dc4ea1cde40, 0x69add6a2590640, 0x5f4cf5fa1cd445, 0x610c750200b81f,
   0x6751679188aa02, 0x691236ea58801f, 0xd51f4d45ca0c1a06, 0xd228b1a792588a08]

def area3 : Nat := 0x420000000000000000000400000000000000b0311d1e5000300502109442082004008b4a5121c966

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F136

namespace Seven.GateStar.Bank

theorem r001044151 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs044F.fits Hubs151F.fits Hubs001N.sound Hubs044F.sound Hubs151F.sound true 1 Joint.F136.selected Joint.F136.complete

end Seven.GateStar.Bank
