module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs304FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2296

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs304F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨98,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a4421902a, 0x330929044607, 0x34874ba0f22a, 0x322641949c10,
   0x3087a1648008, 0x2dd4720caa10, 0x1a149598a4, 0x301791289023,
   0x2f27623c8208, 0x3487ab5d1c1c, 0x167a90aa2a, 0x19f4957682]

def area0 : Nat := 0x65300006530000000194c000000000000000000001909763c00000000000000c87000000000032130001909cb7db193a7c653fb7df5f8335f9f3a7e0cdff7e0cd8335f1f0000000000052600005260000000149800000000000000000802785b715ce571dccf7792f5f77bdfecbfb97e4bd0002f7fdfdd95b696dd76fffdf6f13f1fff7dfd852ffff6bf1799b79

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34c7a9107e08, 0x524782b92c4011, 0x2c85e2386420, 0x33a941acc21c,
   0x19d3e9724e, 0x2ec50a088a0a, 0x2dd5da389c47, 0x2b2401e8b210,
   0x32549a003810, 0x2b2472346423, 0x3167cb591407, 0x322763388208]

def area1 : Nat := 0x14d0000aefc5343efa1950002fbfaefc000befc00014d053400018460001846000000000000000001846000000000018460000000000000000000000000000000000000000000000000f5d9846a189d76a4999462102966e599946e59a96635d3d76e0194410000000000000000000000000000e0180000003c47e01bd5feabb53b2aab59d5b2feeffefd5597bad6cb5b2c28a2100000865642a04101042b2a1959eb81042100104210252e

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3086b2ecca1c, 0x180bc90015, 0x306763ad042a, 0x1a41e48023,
   0x5e4c8401142208, 0x2eb671e4b820, 0x2c847990b815, 0x33a783a4b008,
   0x5ae9241954641e, 0x17630c9210, 0x2a448234aa15, 0x326439004009]

def area2 : Nat := 0x1c07701c0000d843610001f670d840000d8400000000000000000000251500025154208000d67d08200010820000000c8700000000000887000000000000003018c870000c06000059c94f600000a60980260420800042092e65bd96f242094f6000000000000000000000836800000020da0000000977c000cde400022100000d8436122108840d85c87eff4884eff70188873e1f74be51589f277587ebf7f9fffeff887233c94f4000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2b2491546423, 0x330491148227, 0x34876358540b, 0x1923ad3a64,
   0x19f3b12441, 0x344843208e10, 0x34064154a02a, 0x2f24391c8a08,
   0x3226ea0c6e10, 0x34f96290d61c, 0x32e843c99823, 0x332762086810]

def area3 : Nat := 0x208900000000000000822400000000000000000000000000000000000000439a1b8000000000010e6439800086e8000442665a19437f9048177944a4770dfe4000048065000000000000000880e1b800023bb86e2203000220300000008a2d826609a089e89c12c04b3a2786b632f880e32f880e089000008a253065019409ce4398fde000065067b89ce4398fde

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x5b0ce32970400b, 0x1a4321722a, 0x18b300c815, 0x1521909c23,
   0x1662ed2449, 0x305769546420, 0x2f25d99caa15, 0x2fc75b590e47,
   0x2cc491e49620, 0x32a6a2c4b820, 0x59e832a8c84410, 0x68ccc3e9041e08]

def area4 : Nat := 0x34fb8024000000000012174fd000448412114c712100000000001043008b000010c022c0010f3c08b000008b022809119200000000000192000000000000000000192000019200008026009000000009000001b5000000006c4db3e0091b12009192000000000000000000000000000000001920000192000019216d30430000494d35f0241253494c0005d7d4c21921253000147028a808a28a8000022d4702aa808a28a800028a9e7a

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,0,4⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,0,4⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2296

namespace Seven.GateStar.Bank

theorem r024304111 : AllLabels ⟨0,2,4⟩ ⟨3,0,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs304F.fits Hubs111F.fits Hubs024N.sound Hubs304F.sound Hubs111F.sound false 1 Joint.F2296.selected Joint.F2296.complete

end Seven.GateStar.Bank
