module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs120FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1057

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs041F.chart Hubs120F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x109101d6ab, 0x100cb10039, 0x1013e99e72, 0x100a590039,
   0x8b17239, 0x1012ad0039, 0x1618650039, 0x1500650039,
   0x1043750039, 0xd59d6ab, 0x102a599e72, 0x14b0223a72]

def area0 : Nat := 0x7946b0b5b4cbda000000000020830f4a9922c04f125b4df5873d40005fd4190f2dfce7f9cd6f5dfd7973f7deff77bccdb65de63ba5b0c2cad6a400046a00a00b891a85ce43b25fef3687dc49b812421b8d6e400062009b88fc35b954c4db07fc6d387dc49b85b46108d6e4000fb44ff8cd0719952c4ef07f461287ff69b35fd6bf2f6ffce7f7afdb7dfd7dfbf7fedb77fefff67fd6bbb5f9ebeaf6ffce7f38fdbfdf9fdfbfbdeeb77fcfbee

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x107c912c39, 0x1012e5e472, 0x10f4b17272, 0x100cb17239,
   0x129041c8ab, 0x1013ea8272, 0x100be95639, 0x9b5f4ab,
   0x100bad2c39, 0xb915639, 0x101475e472, 0x102101f4ab]

def area1 : Nat := 0x7fdadb7df7e24af79e082f98c7f5cb9fc636f9afbd7ddefe77fd8db4dfff3fff7dfed7f9847f4cfdfef77f9aebf7fdffe77fdefbedb7e24af79fed7f9847e4cbdfc637fdaebf79cefff7fd6fbedb7e24ad696292f9847e4cbdf4214ed2ebe79cef7d7fdad23df7f3dfd6d6292f98c7f5cfdf633469aebf7fdff676f9adb716d3125d696000f98c7f545974a7469adb57fdb9277fd8db45fd3125f79dcc5f9847e44f97ce77f98ca57fdbda7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x10111e5872, 0xb90e439, 0x10f4765872, 0x100a1df4e4,
   0x1009725872, 0x1013752c39, 0x1091923ae4, 0x1048caac72,
   0x10eb215639, 0xd59c8ab, 0x143b224839, 0x1558c97272]

def area2 : Nat := 0xffbffffdb27ffbfe9fefbffaf7f9fbef7fbffbfeffebaff7ffffffffcb67ffbfe9fffbffaf7f9ffefffbffffeffebeff7ffff7fffc927ff9febeff3ffaf7f9bfa7ffbfffecffebaff7ffffffffca67ffbfebfefbffaf7f9fbef7fbffffeffebeff7ffffffffef67ffbfebfefbffaf7f9ffef7fbfffffffefeff7fffafffbdb27ffbfe9fce3ffaf7f9fbaf3ebefabcefebaff7bffe7ffbd367ffbfebeebbffaf7f9ffef3bbeeeaeffebeff7b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1043924839, 0x1013ae8272, 0x109101e4ab, 0xd5a3a39,
   0x100a397239, 0xc755672, 0x1099c5f4ab, 0x102549d6ab,
   0x1018b97239, 0x1030928272, 0xc75c872, 0x10213df4ab]

def area3 : Nat := 0x7946d96ff77bcfe73ffd7dd77dcfef7fbdfe737ddf7f7ffd77944cb4fff7bcff7bfff7fdf7defefffb7ff7bfdfd7b5def779c6882fff7beff7ffffbdd77dffefffb7ff7e7ddf7b5fff779c6c96ff77bcfe73ffffdd779cfef7fb5ff7e7ddf7b5fef77944c20fff7bcfd6b7ff7fdf7defefffb7df7b7d7d7b5de7579e4500ff7fbcfe73fffbdd77dcfaf7fbdff7ff5df7f7dfff7946882ff77bcfe73ffd3dd779cfaf6fb5fe72fddf7b5fef7

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x100bc92c39, 0x100a58f239, 0xd5a3aab, 0xb24f239,
   0x102475e4ab, 0x101474f239]

def area4 : Nat := 0x7dc4f70dff6121f7dfed7d0055f5dbf7771f37ef5d7dcfff77dc4f70dff6121f7dfed7d0055f5dbf7771f37ef5d7dcfff700000005e54000e71fed7d0051c51a47251e31e505700cc977dc4f70dff6121f7dfed7d0055f5dbf7771f37ef5d7dcfff75944000df74000e71fed7d0051c5db67251e33e71d794ded75dc4530df74000f6dee93d005595db67731a22e71d7dcd3f700000005e54000e61ee93d0051851a47211a20e505700c097

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1057

namespace Seven.GateStar.Bank

theorem r005041120 : AllLabels ⟨0,0,5⟩ ⟨0,4,1⟩ ⟨1,2,0⟩ :=
  Masks.labels Hubs005N.fits Hubs041F.fits Hubs120F.fits Hubs005N.sound Hubs041F.sound Hubs120F.sound Joint.F1057.complete.read

end Seven.GateStar.Bank
