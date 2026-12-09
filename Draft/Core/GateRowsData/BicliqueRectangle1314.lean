module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs301FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1314

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs301F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66724843c8f255, 0x6751675a384607, 0x66cec4ea388e1c, 0x690fa75b751c11,
   0x658f2469acaa10, 0x6751575a389207, 0x66722843d16487, 0x5d696489808e22,
   0x32c67a00b80e, 0x68316773ad240e, 0x6953384375645a, 0x668f24b200b207]

def area0 : Nat := 0x962e58b966c58b126e48b966a5928228490022a401920e5099426509962c509966e58b14244908208491062e483920e509

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcc608eb601ecf24f, 0xcce18f2592202610, 0x333842e48e1c, 0x648d65c9e4b01c,
   0x658cf4ea00aa4e, 0x682eb47134200e, 0x658d8679e47e2f, 0x5f4a44b1e4aa30,
   0xcd1e0993c9381207, 0xd3e08f277ac4da47, 0xcf22cd45cac4b20d, 0x62ceb4b1301c0d]

def area1 : Nat := 0x2eb8886000010144209860ca400004003290ca0886663810100025c3f5b6403f5beda95718d61b4a550484255040502483

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x674fa752383e07, 0x54899471248e07, 0x672c44ba388e1c, 0x6670575b048e1c,
   0x6950859a388e07, 0x68324781acaa0e, 0x68aba47130440e, 0x6830048954560e,
   0x68cc9471608007, 0x658f2752990018, 0x6612475a98901c, 0x648ee5d1ac980e]

def area2 : Nat := 0x5a4800a5a6869200014001041408104069250000000a480022828000d0a000072aac08202248a000880870a0a080028000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x604eb4b1002609, 0x69f01431988e1e, 0x61edb62a911c0b, 0x690eb6017c660f,
   0xcb1ac8a271184e07, 0xd3a82ea57a38280e, 0xc85724d238602607, 0xd05748e348c03e0e]

def area3 : Nat := 0x388000030800000000c204018004000400430800000800200000000008000000000000000000208200000000200000

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1314

namespace Seven.GateStar.Bank

theorem r011301151 : AllLabels ⟨0,1,1⟩ ⟨3,0,1⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs301F.fits Hubs151F.fits Hubs011N.sound Hubs301F.sound Hubs151F.sound true 2 Joint.F1314.selected Joint.F1314.complete

end Seven.GateStar.Bank
