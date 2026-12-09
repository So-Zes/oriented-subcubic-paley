module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs021FSound
public import Draft.Core.GateRowsData.Hubs133FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1968

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs133F.chart Hubs021F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb90e439, 0x101821e472, 0x101051c839, 0x102880f239,
   0xc755672, 0xa317239, 0x103bca1039, 0xb9e8272,
   0x1068715672, 0x108b8e4839, 0x117839c839, 0x10b01de472]

def area0 : Nat := 0x1692292ff4d8c20003fd3fffffdbff4ffeb1693ffffff4000ffcfbdaffedde46183fdbffeffd377918e4ff6ffdbffeffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x10c070f239, 0x14687ce400, 0x12504c7200, 0x1068316472,
   0x1263917239, 0x108d05c839, 0x11821dc839, 0x1069696472,
   0x1043900eab, 0x126b8a4839, 0x103ae266e4, 0xad61039]

def area1 : Nat := 0xe3794d25348000e37800000036de735b09cca736dad3780008a605b2021228ff3bc5b09294002ca33eef9ee400002127bc

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x11e1528272, 0x1052ca1039, 0x1068f97272, 0x118be99e72,
   0x118cb10039, 0x118a590039, 0x1043924839, 0x118c752c39,
   0x100bc88000, 0x130b917239, 0xb915639, 0x102a388000]

def area2 : Nat := 0xffd5651596700dffd400000036514030000ffd7ff5002000002131091080000ff94420ff97529ff97fe51080000c637fe5

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1021c88e00, 0xaac8000, 0x10d9656472, 0x10683a4839,
   0x106b900eab, 0xd58e400, 0xaac7200, 0x1073c95600,
   0x106c21e4ab, 0x1062ca4839, 0x1098895639, 0xb35f4ab]

def area3 : Nat := 0xffd7ffefffffbaffdbfbf0003ffffefbfbaffd7ffc08231050000086735041073585b616c0086735808677d05b016c0086

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x9f19e00, 0x9690000, 0x108421e4ab, 0x106aca4839,
   0x1039d55600, 0x1069d55600, 0x106a1c8000, 0x10f9719e00,
   0x109aad0000, 0xc759e00]

def area4 : Nat := 0x4b484108a4ac02ba4b6d20002e928a48000db4b2d20003efa0000000000000010400006318000000041010418c60000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1968

namespace Seven.GateStar.Bank

theorem r014133021 : AllLabels ⟨0,1,4⟩ ⟨1,3,3⟩ ⟨0,2,1⟩ :=
  Masks.labels Hubs014N.fits Hubs133F.fits Hubs021F.fits Hubs014N.sound Hubs133F.sound Hubs021F.sound Joint.F1968.complete.read

end Seven.GateStar.Bank
